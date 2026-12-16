import Pipeline.Surface.Tr.FragmentScalarReader

/-! # Experimental #273, pinned ast_dump --inventory outputs

The two ASCII files differ only at graph byte 2096. Keep the common
parts verbatim, including inventory and the final newline. SHA-256
pins from the scalar experiment at 35d1704b are
155efd4199908098adde62a92e47144f616353667d7d022d134f6497957fd476 (two)
33f671be9087d4c660a78a4a6f234bdfa7f1f146eeace7f8db723e017b71c68a (one).
-/

namespace Pipeline.Surface.Tr.Fragment.ScalarExport

private def before : List Chunk := [
  chunk% "{\"entry\":\"capture.spock\",\"files\":[{\"ast\":{\"items\":[{\"Type\":{\"def\":{\"Variant\"",
  chunk% ":[{\"name\":{\"span\":{\"hi\":12,\"lo\":11},\"text\":\"A\"},\"payload\":\"None\",\"span\":{\"hi",
  chunk% "\":12,\"lo\":11}},{\"name\":{\"span\":{\"hi\":16,\"lo\":15},\"text\":\"B\"},\"payload\":\"None",
  chunk% "\",\"span\":{\"hi\":16,\"lo\":15}}]},\"name\":{\"span\":{\"hi\":6,\"lo\":5},\"text\":\"E\"},\"sp",
  chunk% "an\":{\"hi\":16,\"lo\":0},\"type_params\":[]}},{\"Struct\":{\"derived\":[],\"fields\":[{\"",
  chunk% "name\":{\"span\":{\"hi\":29,\"lo\":28},\"text\":\"n\"},\"span\":{\"hi\":34,\"lo\":28},\"ty\":{\"",
  chunk% "kind\":{\"Path\":[{\"segments\":[{\"span\":{\"hi\":34,\"lo\":31},\"text\":\"Int\"}],\"span\":",
  chunk% "{\"hi\":34,\"lo\":31}},[]]},\"span\":{\"hi\":34,\"lo\":31}}}],\"name\":{\"span\":{\"hi\":25,",
  chunk% "\"lo\":24},\"text\":\"S\"},\"span\":{\"hi\":36,\"lo\":17},\"type_params\":[]}},{\"Impl\":{\"i",
  chunk% "tems\":[{\"body\":{\"span\":{\"hi\":84,\"lo\":70},\"stmts\":[],\"tail\":{\"kind\":{\"Struct\"",
  chunk% ":{\"base\":null,\"fields\":[[{\"span\":{\"hi\":77,\"lo\":76},\"text\":\"n\"},{\"kind\":{\"Int",
  chunk% "\":0},\"span\":{\"hi\":80,\"lo\":79}}]],\"path\":{\"segments\":[{\"span\":{\"hi\":73,\"lo\":7",
  chunk% "2},\"text\":\"S\"}],\"span\":{\"hi\":73,\"lo\":72}},\"type_args\":[]}},\"span\":{\"hi\":82,\"",
  chunk% "lo\":72}}},\"is_spec\":false,\"kind\":\"Action\",\"name\":{\"span\":{\"hi\":62,\"lo\":57},\"",
  chunk% "text\":\"start\"},\"params\":[],\"ret\":{\"kind\":{\"Path\":[{\"segments\":[{\"span\":{\"hi\"",
  chunk% ":69,\"lo\":68},\"text\":\"S\"}],\"span\":{\"hi\":69,\"lo\":68}},[]]},\"span\":{\"hi\":69,\"lo",
  chunk% "\":68}},\"self_param\":null,\"span\":{\"hi\":84,\"lo\":50}},{\"body\":{\"span\":{\"hi\":233",
  chunk% ",\"lo\":112},\"stmts\":[{\"Let\":{\"pattern\":{\"kind\":{\"Path\":{\"segments\":[{\"span\":{",
  chunk% "\"hi\":123,\"lo\":122},\"text\":\"x\"}],\"span\":{\"hi\":123,\"lo\":122}}},\"span\":{\"hi\":12",
  chunk% "3,\"lo\":122}},\"span\":{\"hi\":143,\"lo\":118},\"ty\":null,\"value\":{\"kind\":{\"Binary\":",
  chunk% "{\"lhs\":{\"kind\":{\"Binary\":{\"lhs\":{\"kind\":{\"Field\":{\"base\":{\"kind\":\"SelfValue\"",
  chunk% ",\"span\":{\"hi\":132,\"lo\":128}},\"field\":{\"span\":{\"hi\":134,\"lo\":133},\"text\":\"n\"}",
  chunk% "}},\"span\":{\"hi\":134,\"lo\":128}},\"op\":\"Add\",\"rhs\":{\"kind\":{\"Int\":1},\"span\":{\"h",
  chunk% "i\":138,\"lo\":137}}}},\"span\":{\"hi\":138,\"lo\":128}},\"op\":\"Add\",\"rhs\":{\"kind\":{\"I",
  chunk% "nt\":1},\"span\":{\"hi\":142,\"lo\":141}}}},\"span\":{\"hi\":142,\"lo\":128}}}},{\"Let\":{\"",
  chunk% "pattern\":{\"kind\":{\"Path\":{\"segments\":[{\"span\":{\"hi\":150,\"lo\":149},\"text\":\"x\"",
  chunk% "}],\"span\":{\"hi\":150,\"lo\":149}}},\"span\":{\"hi\":150,\"lo\":149}},\"span\":{\"hi\":155",
  chunk% ",\"lo\":145},\"ty\":null,\"value\":{\"kind\":{\"Int\":"]

private def after : List Chunk := [
  chunk% "},\"span\":{\"hi\":154,\"lo\":153}}}}],\"tail\":{\"kind\":{\"Struct\":{\"base\":null,\"fiel",
  chunk% "ds\":[[{\"span\":{\"hi\":173,\"lo\":172},\"text\":\"n\"},{\"kind\":{\"Path\":{\"segments\":[{",
  chunk% "\"span\":{\"hi\":176,\"lo\":175},\"text\":\"x\"}],\"span\":{\"hi\":176,\"lo\":175}}},\"span\":",
  chunk% "{\"hi\":176,\"lo\":175}}]],\"path\":{\"segments\":[{\"span\":{\"hi\":169,\"lo\":168},\"text",
  chunk% "\":\"S\"}],\"span\":{\"hi\":169,\"lo\":168}},\"type_args\":[]}},\"span\":{\"hi\":178,\"lo\":1",
  chunk% "68}}},\"is_spec\":false,\"kind\":\"Action\",\"name\":{\"span\":{\"hi\":100,\"lo\":96},\"tex",
  chunk% "t\":\"step\"},\"params\":[],\"ret\":{\"kind\":{\"Path\":[{\"segments\":[{\"span\":{\"hi\":111",
  chunk% ",\"lo\":110},\"text\":\"S\"}],\"span\":{\"hi\":111,\"lo\":110}},[]]},\"span\":{\"hi\":111,\"l",
  chunk% "o\":110}},\"self_param\":{\"mode\":\"Move\",\"span\":{\"hi\":105,\"lo\":101}},\"span\":{\"hi",
  chunk% "\":233,\"lo\":89}},{\"body\":{\"span\":{\"hi\":271,\"lo\":263},\"stmts\":[],\"tail\":{\"kind",
  chunk% "\":{\"Bool\":true},\"span\":{\"hi\":269,\"lo\":265}}},\"is_spec\":false,\"kind\":\"Fn\",\"na",
  chunk% "me\":{\"span\":{\"hi\":248,\"lo\":241},\"text\":\"allowed\"},\"params\":[],\"ret\":{\"kind\":",
  chunk% "{\"Path\":[{\"segments\":[{\"span\":{\"hi\":262,\"lo\":258},\"text\":\"Bool\"}],\"span\":{\"h",
  chunk% "i\":262,\"lo\":258}},[]]},\"span\":{\"hi\":262,\"lo\":258}},\"self_param\":{\"mode\":\"Mov",
  chunk% "e\",\"span\":{\"hi\":253,\"lo\":249}},\"span\":{\"hi\":271,\"lo\":238}},{\"body\":{\"span\":{",
  chunk% "\"hi\":312,\"lo\":298},\"stmts\":[],\"tail\":{\"kind\":{\"Binary\":{\"lhs\":{\"kind\":{\"Fiel",
  chunk% "d\":{\"base\":{\"kind\":\"SelfValue\",\"span\":{\"hi\":304,\"lo\":300}},\"field\":{\"span\":{",
  chunk% "\"hi\":306,\"lo\":305},\"text\":\"n\"}}},\"span\":{\"hi\":306,\"lo\":300}},\"op\":\"Lt\",\"rhs\"",
  chunk% ":{\"kind\":{\"Int\":2},\"span\":{\"hi\":310,\"lo\":309}}}},\"span\":{\"hi\":310,\"lo\":300}}",
  chunk% "},\"is_spec\":false,\"kind\":\"Fn\",\"name\":{\"span\":{\"hi\":283,\"lo\":279},\"text\":\"saf",
  chunk% "e\"},\"params\":[],\"ret\":{\"kind\":{\"Path\":[{\"segments\":[{\"span\":{\"hi\":297,\"lo\":2",
  chunk% "93},\"text\":\"Bool\"}],\"span\":{\"hi\":297,\"lo\":293}},[]]},\"span\":{\"hi\":297,\"lo\":2",
  chunk% "93}},\"self_param\":{\"mode\":\"Move\",\"span\":{\"hi\":288,\"lo\":284}},\"span\":{\"hi\":31",
  chunk% "2,\"lo\":276}}],\"span\":{\"hi\":314,\"lo\":37},\"trait_args\":[],\"trait_path\":null,\"t",
  chunk% "y\":{\"span\":{\"hi\":43,\"lo\":42},\"text\":\"S\"},\"ty_args\":[],\"type_params\":[]}},{\"S",
  chunk% "pec\":{\"entries\":[{\"Set\":{\"key\":{\"span\":{\"hi\":335,\"lo\":331},\"text\":\"init\"},\"s",
  chunk% "pan\":{\"hi\":347,\"lo\":331},\"value\":{\"kind\":{\"Path\":{\"segments\":[{\"span\":{\"hi\":",
  chunk% "339,\"lo\":338},\"text\":\"S\"},{\"span\":{\"hi\":346,\"lo\":341},\"text\":\"start\"}],\"span",
  chunk% "\":{\"hi\":346,\"lo\":338}}},\"span\":{\"hi\":346,\"lo\":338}}}},{\"Set\":{\"key\":{\"span\":",
  chunk% "{\"hi\":352,\"lo\":348},\"text\":\"next\"},\"span\":{\"hi\":363,\"lo\":348},\"value\":{\"kind",
  chunk% "\":{\"Path\":{\"segments\":[{\"span\":{\"hi\":356,\"lo\":355},\"text\":\"S\"},{\"span\":{\"hi\"",
  chunk% ":362,\"lo\":358},\"text\":\"step\"}],\"span\":{\"hi\":362,\"lo\":355}}},\"span\":{\"hi\":362",
  chunk% ",\"lo\":355}}}}],\"name\":{\"span\":{\"hi\":328,\"lo\":320},\"text\":\"behavior\"},\"span\":",
  chunk% "{\"hi\":365,\"lo\":315}}},{\"Model\":{\"base\":null,\"entries\":[{\"Spec\":{\"span\":{\"hi\"",
  chunk% ":399,\"lo\":383},\"spec\":{\"segments\":[{\"span\":{\"hi\":398,\"lo\":390},\"text\":\"behav",
  chunk% "ior\"}],\"span\":{\"hi\":398,\"lo\":390}}}},{\"Set\":{\"key\":{\"span\":{\"hi\":415,\"lo\":40",
  chunk% "4},\"text\":\"constraints\"},\"span\":{\"hi\":431,\"lo\":404},\"value\":{\"kind\":{\"Seq\":[",
  chunk% "{\"kind\":{\"Path\":{\"segments\":[{\"span\":{\"hi\":420,\"lo\":419},\"text\":\"S\"},{\"span\"",
  chunk% ":{\"hi\":429,\"lo\":422},\"text\":\"allowed\"}],\"span\":{\"hi\":429,\"lo\":419}}},\"span\":",
  chunk% "{\"hi\":429,\"lo\":419}}]},\"span\":{\"hi\":430,\"lo\":418}}}},{\"Set\":{\"key\":{\"span\":{",
  chunk% "\"hi\":446,\"lo\":436},\"text\":\"invariants\"},\"span\":{\"hi\":459,\"lo\":436},\"value\":{",
  chunk% "\"kind\":{\"Seq\":[{\"kind\":{\"Path\":{\"segments\":[{\"span\":{\"hi\":451,\"lo\":450},\"tex",
  chunk% "t\":\"S\"},{\"span\":{\"hi\":457,\"lo\":453},\"text\":\"safe\"}],\"span\":{\"hi\":457,\"lo\":45",
  chunk% "0}}},\"span\":{\"hi\":457,\"lo\":450}}]},\"span\":{\"hi\":458,\"lo\":449}}}},{\"Set\":{\"ke",
  chunk% "y\":{\"span\":{\"hi\":472,\"lo\":464},\"text\":\"deadlock\"},\"span\":{\"hi\":480,\"lo\":464}",
  chunk% ",\"value\":{\"kind\":{\"Bool\":true},\"span\":{\"hi\":479,\"lo\":475}}}}],\"name\":{\"span\"",
  chunk% ":{\"hi\":376,\"lo\":372},\"text\":\"demo\"},\"span\":{\"hi\":482,\"lo\":366}}}]},\"module\":",
  chunk% "\"capture\",\"path\":\"capture.spock\"}],\"inventory\":[{\"fairness\":0,\"invariant\":[\"",
  chunk% "S::safe\"],\"model\":\"demo\",\"refinement\":[],\"step_property\":[],\"temporal\":[]}],",
  chunk% "\"lowered\":{\"demo\":null},\"models\":[\"demo\"],\"root\":\".\"}\n"]

def chunks (primary : Bool) :=
  before ++ (if primary then chunk% "2" else chunk% "1") :: after

def pinned (primary : Bool) : String := text (chunks primary)

end Pipeline.Surface.Tr.Fragment.ScalarExport
