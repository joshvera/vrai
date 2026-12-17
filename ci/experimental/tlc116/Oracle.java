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
        System.exit(EC.ExitStatus.errorConstantToExitStatus(tlc.process()));
    }
}
