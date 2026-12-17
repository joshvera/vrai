package io.github.tlaplus.hardening.workflow.tlc;

import tlc2.TLC;
import tlc2.output.EC;
import util.SimpleFilenameToStream;
import util.ToolIO;

// Same entry points as TlcWorkerMain. TLC.main also initializes an optional mail
// client that the campaign explicitly excludes from the classpath.
public final class Oracle {
    public static void main(String[] args) throws Exception {
        Class.forName("com.google.gson.JsonElement");
        var dir = System.getProperty("user.dir");
        ToolIO.out = System.out;
        ToolIO.err = System.out;
        ToolIO.setUserDir(dir);
        var tlc = new TLC();
        tlc.setResolver(new SimpleFilenameToStream(dir));
        if (!tlc.handleParameters(args)) {
            throw new IllegalArgumentException("invalid TLC parameters");
        }
        var code = tlc.process();
        var stage = TlcOutcomeClassifier.classifyErrorCode(code, "").outcome();
        System.out.printf("TLC_RAW %d %s%n", code, stage);
        System.exit(EC.ExitStatus.errorConstantToExitStatus(code));
    }
}
