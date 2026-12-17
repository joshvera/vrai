// Use the pinned generator's actual target streams, decoders and stage renderers.
package io.github.tlaplus.hardening.workflow.input;

import io.github.tlaplus.hardening.config.FuzzTlaConfig;
import io.github.tlaplus.hardening.config.TomlConfig;
import io.github.tlaplus.hardening.corpus.CorpusInput;
import io.github.tlaplus.hardening.gen.InputKind;
import io.github.tlaplus.hardening.workflow.apalache.ApalacheIrJson;
import io.github.tlaplus.hardening.workflow.spec.SpecDecoders;
import io.github.tlaplus.hardening.workflow.spec.SpecText;
import io.github.tlaplus.hardening.workflow.tlc.TlcConfiguration;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.MessageDigest;
import java.util.HexFormat;
import java.util.SplittableRandom;

public final class Recover {
    // Only for direct PBT draws. No admission, exploration or mutation of other models.
    private static byte[] find(FuzzTlaConfig config, int generation, byte[] wanted) throws Exception {
        var sha = MessageDigest.getInstance("SHA-256");
        var seed = InputStage.generationSeed(config.seeds().generator(), generation);
        var source = new PbtCandidates(config.pbt());
        for (int ordinal = 0; ordinal < config.mutator().generationSize(); ordinal++) {
            var random = new SplittableRandom(InputStage.derivedSeed(seed, ordinal));
            var target = source.claim(random.split());
            var stream = random.split();
            for (int draw = 0; draw < 10_000; draw++) {
                var input = target.draw(stream).input();
                if (MessageDigest.isEqual(sha.digest(input), wanted)) {
                    System.out.printf("PBT match generation=%d ordinal=%d draw=%d%n", generation, ordinal, draw);
                    return input;
                }
            }
        }
        throw new IllegalStateException("missing PBT input");
    }

    public static void main(String[] args) throws Exception {
        var config = TomlConfig.read(Path.of("inventory/config.toml"));
        var decoders = SpecDecoders.prepare(config, config.workflow().technique());
        var work = Path.of(args[0]);
        var wanted = HexFormat.of().parseHex(args[1]);
        var input = args.length == 3 ? find(config, Integer.parseInt(args[2]), wanted) : System.in.readAllBytes();
        if (!MessageDigest.isEqual(MessageDigest.getInstance("SHA-256").digest(input), wanted)) {
            throw new IllegalArgumentException("input identity mismatch");
        }
        var artifact = decoders.decode(new CorpusInput(InputKind.MODULE, input));
        var configs = TlcConfiguration.texts(artifact.request());
        if (configs.size() != 1) {
            throw new IllegalStateException("expected one TLC invocation");
        }
        Files.writeString(work.resolve("FuzzInput.tla"), SpecText.render(artifact));
        Files.writeString(work.resolve("FuzzInput.json"), ApalacheIrJson.render(artifact.module()));
        Files.writeString(work.resolve("FuzzInput.cfg"), configs.getFirst());
    }
}
