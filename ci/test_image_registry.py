"""Keep Docker Hub, including implicit library images, off CI runners."""

import ast
from pathlib import Path
import re
import shlex
import unittest

from test_workflow_env import workflows


def explicit_registry(image: str) -> bool:
    registry, _, name = image.removeprefix("docker://").partition("/")
    host, _, port = registry.lower().partition(":")
    host = host.rstrip(".")
    if not name or re.search(r"(^|\.)(docker\.io|hub\.docker\.com)$", host):
        return False
    return "." in host or host == "localhost" or port.isdigit()


def cli_images(words: list[str]):
    if not words or words[0].split("/")[-1] not in ("docker", "podman", "nerdctl"):
        return
    args = iter(words[1:])
    verb = next(args, "")
    if verb in ("image", "container"):
        verb = next(args, "")
    if verb not in ("run", "create", "pull"):
        return
    for arg in args:
        if not arg.startswith("-"):
            yield arg
            return
        if arg in ("-v", "--volume", "-e", "--env", "-w", "--workdir", "-u", "--user",
                   "--mount", "--tmpfs", "--platform", "--name", "--network", "--pull",
                   "--entrypoint", "--env-file", "-p", "--publish", "--memory"):
            next(args, None)


def script_images(script: str):
    script = script.replace("\\\n", " ")
    for line in script.splitlines():
        if line.lstrip().startswith("#"):
            continue
        for cmd in re.finditer(r"\b(?:docker|podman|nerdctl)\s+(?:image\s+|container\s+)?(?:run|create|pull)\s+", line):
            yield from cli_images(shlex.split(line[cmd.start():], comments=True))
    for image in re.findall(r"""docker://([^\s'"]+)""", script):
        if image.startswith("$"):
            variable = re.match(r"\$(\w+)", image)
            if variable:
                value = re.search(rf"(?m)^\s*{variable[1]}=([^\s]+)", script)
                if value:
                    image = image.replace(variable[0], value[1], 1)
        yield image


def workflow_images(node):
    if isinstance(node, list):
        for child in node:
            yield from workflow_images(child)
    elif isinstance(node, dict):
        for key, value in node.items():
            if isinstance(value, str):
                if key in ("image", "container") or (key == "uses" and value.startswith("docker://")):
                    yield value
                if key == "run":
                    yield from script_images(value)
            else:
                yield from workflow_images(value)


def python_images(text: str):
    """Check literal commands and argv lists, including [*docker_args, IMAGE, ...]."""
    tree = ast.parse(text)
    names = {target.id: node.value for node in ast.walk(tree) if isinstance(node, ast.Assign)
             for target in node.targets if isinstance(target, ast.Name)}
    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple)) and node.elts:
            items = node.elts
            if isinstance(items[0], ast.Starred) and isinstance(items[0].value, ast.Name):
                prefix = names.get(items[0].value.id)
                if isinstance(prefix, (ast.List, ast.Tuple)):
                    items = prefix.elts + items[1:]
            words = []
            for item in items:
                if isinstance(item, ast.Name):
                    item = names.get(item.id)
                words.append(item.value if isinstance(item, ast.Constant)
                             and isinstance(item.value, str) else "?")
            yield from cli_images(words)
        elif isinstance(node, ast.Call) and node.args:
            fn = node.func
            if getattr(fn, "attr", getattr(fn, "id", "")) in (
                    "run", "Popen", "check_call", "check_output", "call", "system", "popen"):
                command = node.args[0]
                if isinstance(command, ast.Constant) and isinstance(command.value, str):
                    yield from script_images(command.value)


def dockerfile_images(text: str):
    stages = {"scratch"}
    for line in text.splitlines():
        syntax = re.match(r"\s*#\s*syntax\s*=\s*(\S+)", line, re.I)
        if syntax:
            yield syntax[1]
        if re.match(r"\s*FROM\s", line, re.I):
            words = shlex.split(line, comments=True)
            ref = next(w for w in words[1:] if not w.startswith("--"))
            if ref not in stages:
                yield ref
            if words[-2].lower() == "as":
                stages.add(words[-1])
        if re.match(r"\s*COPY\s", line, re.I):
            for ref in re.findall(r"--from=(\S+)", line):
                if ref not in stages and not ref.isdigit():
                    yield ref


def file_images(path: Path):
    text = path.read_text()
    if "Dockerfile" in path.name or "Containerfile" in path.name:
        yield from dockerfile_images(text)
        yield from script_images(text)
    elif path.suffix == ".py":
        yield from python_images(text)
    else:
        yield from script_images(text)


class ImageRegistry(unittest.TestCase):
    def test_ci_images(self):
        for name, doc in workflows().items():
            for image in workflow_images(doc):
                with self.subTest(path=name, image=image):
                    self.assertTrue(explicit_registry(image), "expected an explicit non-Hub registry")
        for path in Path("ci").rglob("*"):
            if path.is_file() and (path.suffix in (".py", ".sh", ".bash", ".js", ".ts") or
                                   path.name == "justfile" or "Dockerfile" in path.name or
                                   "Containerfile" in path.name or path.stat().st_mode & 0o111):
                for image in file_images(path):
                    with self.subTest(path=str(path), image=image):
                        self.assertTrue(explicit_registry(image), "expected an explicit non-Hub registry")

    def test_python_invocations(self):
        code = """args = ["docker", "run", "--rm", "-v", mount]
subprocess.run([*args, "ubuntu:24.04", *command])
IMAGE = "docker.io/example/tool:1"
subprocess.run(["docker", "pull", "--quiet", IMAGE])
subprocess.run("docker run busybox true", shell=True)
"""
        self.assertCountEqual(list(python_images(code)), ["ubuntu:24.04", "docker.io/example/tool:1", "busybox"])

    def test_build_inputs(self):
        recipe = """# syntax=docker/dockerfile:1
FROM --platform=linux/amd64 ubuntu:24.04 AS builder
FROM scratch
COPY --from=builder /bin /bin
COPY --from=docker.io/library/busybox /bin/sh /bin/sh
"""
        self.assertEqual(list(dockerfile_images(recipe)),
                         ["docker/dockerfile:1", "ubuntu:24.04", "docker.io/library/busybox"])

    def test_registry_examples(self):
        for image in ("ubuntu", "ubuntu:24.04", "library/ubuntu", "org/name:1", "docker.io/foo/bar",
                      "docker://index.docker.io/ubuntu", "registry-1.docker.io/library/ubuntu"):
            self.assertFalse(explicit_registry(image), image)
        self.assertTrue(explicit_registry("ghcr.io/vrai-lang/ubuntu@sha256:" + "0" * 64))
        self.assertTrue(explicit_registry("mirror.gcr.io/library/ubuntu"))
        workflow = {"container": "ubuntu", "services": {"db": {"image": "postgres:16"}},
                    "steps": [{"uses": "docker://org/action"}, {"run": "docker pull alpine"}]}
        self.assertEqual(list(workflow_images(workflow)),
                         ["ubuntu", "postgres:16", "docker://org/action", "alpine"])
        self.assertEqual(list(script_images("sudo docker run --rm -v src:dest ubuntu:24.04 true")),
                         ["ubuntu:24.04"])
