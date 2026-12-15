import assert from "node:assert/strict";
import { test } from "node:test";
import { checkArgs } from "../runner/server.mjs";

const request = { files: [], paths: ["model.spock"] };
const base = ["check", "--local", "model.spock"];

test("explicit cloud reductions reach the local check even with unreduced CLI defaults", () => {
  for (const [coi, por, flags] of [
    [false, false, ["--exact"]],
    [true, false, ["--coi", "--no-por"]],
    [false, true, ["--no-coi", "--por"]],
    [true, true, ["--coi", "--por"]],
  ]) {
    const body = { ...request, coi, por, no_coi: !coi, no_por: !por, exact: !coi && !por };
    assert.deepEqual(checkArgs(body), [...base, ...flags]);
  }
});

test("omitted or false negative flags alone never opt into a reduction", () => {
  assert.deepEqual(checkArgs(request), base);
  assert.deepEqual(checkArgs({ ...request, no_coi: false, no_por: false }), base);
  assert.deepEqual(checkArgs({ ...request, no_por: true }), [...base, "--no-por"]);
});

test("explicit disabling, exact and symbolic search take precedence", () => {
  const both = { ...request, coi: true, por: true };
  assert.deepEqual(checkArgs({ ...both, no_coi: true }), [...base, "--no-coi", "--por"]);
  assert.deepEqual(checkArgs({ ...both, no_por: true }), [...base, "--coi", "--no-por"]);
  assert.deepEqual(checkArgs({ ...both, exact: true }), [...base, "--exact"]);
  assert.deepEqual(checkArgs({ ...both, symbolic: true, depth: 4 }), [...base, "--symbolic", "--depth", "4"]);
});
