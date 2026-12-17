// Access InputStage.derivedSeed in its own package. Use only the campaign's public seed and
// SHA-256 index. No admission, exploration or parent selection for unrelated models.
package io.github.tlaplus.hardening.workflow.input;

import io.github.tlaplus.hardening.config.FuzzTlaConfig;
import io.github.tlaplus.hardening.config.TomlConfig;
import io.github.tlaplus.hardening.corpus.CorpusInput;
import io.github.tlaplus.hardening.gen.InputKind;
import io.github.tlaplus.hardening.mutation.ByteMutator;
import io.github.tlaplus.hardening.mutation.MutationOperator;
import io.github.tlaplus.hardening.workflow.apalache.ApalacheIrJson;
import io.github.tlaplus.hardening.workflow.spec.SpecDecoders;
import io.github.tlaplus.hardening.workflow.spec.SpecText;
import io.github.tlaplus.hardening.workflow.tlc.TlcConfiguration;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.HashMap;
import java.util.HexFormat;
import java.util.Objects;
import java.util.Set;
import java.util.SplittableRandom;

public final class Recover {
    private static byte[] find(FuzzTlaConfig config, int generation, byte[] parent, byte[] wanted)
            throws Exception {
        var sha = MessageDigest.getInstance("SHA-256");
        var seed = InputStage.generationSeed(config.seeds().generator(), generation);
        var source = new PbtCandidates(config.pbt());
        var mutator = new ByteMutator(config.mutator().weights(),
                config.mutator().maximumEdits(), config.pbt().maximumInputBytes());
        var size = config.mutator().generationSize();
        var mutants = generation == 0 ? 0 : (int) Math.round(size * config.mutator().feedbackRatio());
        for (int ordinal = parent == null ? mutants : 0; ordinal < (parent == null ? size : mutants); ordinal++) {
            var targetSeed = InputStage.derivedSeed(seed, ordinal);
            if (parent == null) {
                var random = new SplittableRandom(targetSeed);
                var target = source.claim(random.split());
                var stream = random.split();
                for (int draw = 0; draw < 10_000; draw++) {
                    var input = target.draw(stream).input();
                    if (MessageDigest.isEqual(sha.digest(input), wanted)) {
                        return input;
                    }
                }
            } else {
                // Earlier rejected draws and parent selection advance the same stream.
                // Search offsets rather than reconstructing the whole parent pool.
                for (int offset = 1; offset <= 256; offset++) {
                    var random = new SplittableRandom(targetSeed);
                    random.split();
                    var stream = random.split();
                    for (int i = 0; i < offset; i++) {
                        stream.nextLong();
                    }
                    var edit = mutator.mutate(parent, () -> new byte[0], stream);
                    if (edit.operators().contains(MutationOperator.SPLICE)) {
                        continue; // No two-parent edits in the index.
                    }
                    var input = edit.input();
                    if (MessageDigest.isEqual(sha.digest(input), wanted)) {
                        return input;
                    }
                }
            }
        }
        throw new IllegalStateException("missing draw in generation " + generation);
    }

    public static void main(String[] args) throws Exception {
        var config = TomlConfig.read(Path.of("inventory/config.toml"));
        var decoders = SpecDecoders.prepare(config, config.workflow().technique());
        var targets = Set.copyOf(Files.readAllLines(Path.of(args[0], "targets")));
        var recovered = new HashMap<String, byte[]>();
        for (var line : Files.readAllLines(Path.of("lineage.tsv"))) {
            var fields = line.split("\t");
            var id = fields[2];
            var parent = fields[1].equals("-") ? null : Objects.requireNonNull(recovered.get(fields[1]));
            var input = find(config, Integer.parseInt(fields[0]), parent, HexFormat.of().parseHex(id));
            if (recovered.put(id, input) != null) {
                throw new IllegalArgumentException("duplicate input");
            }
            if (!targets.contains(id)) {
                continue;
            }
            var artifact = decoders.decode(new CorpusInput(InputKind.MODULE, input));
            var configs = TlcConfiguration.texts(artifact.request());
            if (configs.size() != 1) {
                throw new IllegalStateException("expected one TLC invocation");
            }
            var work = Files.createDirectory(Path.of(args[0], id));
            Files.writeString(work.resolve("FuzzInput.tla"), SpecText.render(artifact));
            Files.writeString(work.resolve("FuzzInput.json"), ApalacheIrJson.render(artifact.module()));
            Files.writeString(work.resolve("FuzzInput.cfg"), configs.getFirst());
        }
        if (!recovered.keySet().containsAll(targets)) {
            throw new IllegalStateException("incomplete recovery");
        }
    }
}
