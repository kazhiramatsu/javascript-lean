import TestNegativeNames
set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace JsProof.Test262.Negative.Names
#print axioms JsProof.Test262.Negative.Names.check
#print axioms JsProof.Test262.Negative.Names.Scanned.covered
#print axioms JsProof.Test262.Negative.Names.escape_irrelevant
#print axioms JsProof.Test262.Negative.Names.sound
#print axioms JsProof.Test262.Negative.Names.rejects_sound
#print axioms JsProof.Test262.Negative.Names.both
#print axioms JsProof.Test262.Negative.Names.SyntaxError.excludes
example : check false "// café\nvar ok;" = none := by rfl
example : check true "// café\nvar ok;" = none := by rfl
example : check false "var await;" = none := by rfl
example : check true "var await;" = none := by rfl
example : check false "var \\u0061wait;" = none := by rfl
example : check true "var \\u0061wait;" = none := by rfl
example : check false "await: ;" = none := by rfl
example : check true "await: ;" = none := by rfl
example : check false "var classroom;" = none := by rfl
example : check true "var classroom;" = none := by rfl
example : check false "var cl\\u0061ss0;" = none := by rfl
example : check true "var cl\\u0061ss0;" = none := by rfl
example : check false "var \\u{63}lassmate = 3;" = none := by rfl
example : check true "var \\u{63}lassmate = 3;" = none := by rfl
example : check false "var $class;" = none := by rfl
example : check true "var $class;" = none := by rfl
example : check false "var public_ = 1;" = none := by rfl
example : check true "var public_ = 1;" = none := by rfl
example : check false "var let1;" = none := by rfl
example : check true "var let1;" = none := by rfl
example : check false "var \\u{00006F}k;" = none := by rfl
example : check true "var \\u{00006F}k;" = none := by rfl
example : check false "var obj = {class: 1};" = none := by rfl
example : check true "var obj = {class: 1};" = none := by rfl
example : check false "({\\u0063lass: 0});" = none := by rfl
example : check true "({\\u0063lass: 0});" = none := by rfl
example : check false "({false: 1});" = none := by rfl
example : check true "({false: 1});" = none := by rfl
example : check false "({eval});" = none := by rfl
example : check true "({eval});" = none := by rfl
example : check false "eval: ;" = none := by rfl
example : check true "eval: ;" = none := by rfl
example : check false "arguments: ;" = none := by rfl
example : check true "arguments: ;" = none := by rfl
example : check false "var alias = {a} = {class: 42};" = none := by rfl
example : check true "var alias = {a} = {class: 42};" = none := by rfl
example : check false "var x = ({item}) => {};" = none := by rfl
example : check true "var x = ({item}) => {};" = none := by rfl
example : check false "var obj = ({class: x}) => {};" = none := by rfl
example : check true "var obj = ({class: x}) => {};" = none := by rfl
example : check false "var x = {class: y} = {class: 42};" = none := by rfl
example : check true "var x = {class: y} = {class: 42};" = none := by rfl
example : check false "/* var break = 1; */ var ok;" = none := by rfl
example : check true "/* var break = 1; */ var ok;" = none := by rfl
example : check false "// var break = 1;\r\nvar ok;" = none := by rfl
example : check true "// var break = 1;\r\nvar ok;" = none := by rfl
example : check false "true;" = none := by rfl
example : check true "true;" = none := by rfl
example : check false "this;" = none := by rfl
example : check true "this;" = none := by rfl
example : check false "null;" = none := by rfl
example : check true "null;" = none := by rfl
example : check false "false;" = none := by rfl
example : check true "false;" = none := by rfl
example : check false "var include;" = none := by rfl
example : check true "var include;" = none := by rfl
example : check false "var \\u{24}ok;" = none := by rfl
example : check true "var \\u{24}ok;" = none := by rfl
example : check false "var \\u005Fok;" = none := by rfl
example : check true "var \\u005Fok;" = none := by rfl
example : check false "var x\\u0030;" = none := by rfl
example : check true "var x\\u0030;" = none := by rfl
example : check false "var a\\u200C;" = none := by rfl
example : check true "var a\\u200C;" = none := by rfl
example : check false "var let;" = none := by rfl
example : SyntaxError true "var let;" := sound (reason := .strictWord) (by rfl)
example : check false "var y\\u0069eld;" = none := by rfl
example : SyntaxError true "var y\\u0069eld;" := sound (reason := .strictWord) (by rfl)
example : check false "var \\u0070rivate;" = none := by rfl
example : SyntaxError true "var \\u0070rivate;" := sound (reason := .strictWord) (by rfl)
example : check false "var \\u{69}mplements;" = none := by rfl
example : SyntaxError true "var \\u{69}mplements;" := sound (reason := .strictWord) (by rfl)
example : check false "var static = 1;" = none := by rfl
example : SyntaxError true "var static = 1;" := sound (reason := .strictWord) (by rfl)
example : check false "var interface;" = none := by rfl
example : SyntaxError true "var interface;" := sound (reason := .strictWord) (by rfl)
example : check false "var package;" = none := by rfl
example : SyntaxError true "var package;" := sound (reason := .strictWord) (by rfl)
example : check false "var public;" = none := by rfl
example : SyntaxError true "var public;" := sound (reason := .strictWord) (by rfl)
example : check false "var protected;" = none := by rfl
example : SyntaxError true "var protected;" := sound (reason := .strictWord) (by rfl)
example : check false "var alias = ({priv\\u0061te}) => {};" = none := by rfl
example : SyntaxError true "var alias = ({priv\\u0061te}) => {};" := sound (reason := .strictWord) (by rfl)
example : check false "var x = {\\u0079ield} = {yield: 0};" = none := by rfl
example : SyntaxError true "var x = {\\u0079ield} = {yield: 0};" := sound (reason := .strictWord) (by rfl)
example : check false "var eval;" = none := by rfl
example : SyntaxError true "var eval;" := sound (reason := .restrictedWrite) (by rfl)
example : check false "var arguments = 3;" = none := by rfl
example : SyntaxError true "var arguments = 3;" := sound (reason := .restrictedWrite) (by rfl)
example : check false "var x = ({eval}) => {};" = none := by rfl
example : SyntaxError true "var x = ({eval}) => {};" := sound (reason := .restrictedWrite) (by rfl)
example : check false "var x = {arguments} = {arguments: 42};" = none := by rfl
example : SyntaxError true "var x = {arguments} = {arguments: 42};" := sound (reason := .restrictedWrite) (by rfl)
example : SyntaxError false "// café\nvar break;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "// café\nvar break;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var break;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var break;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var \\u0062reak = 5;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var \\u0062reak = 5;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var br\\u{65}ak;;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var br\\u{65}ak;;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var \\u0069\\u006D\\u0070\\u006F\\u0072\\u0074 = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var \\u0069\\u006D\\u0070\\u006F\\u0072\\u0074 = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var \\u{69}\\u{6D}\\u{70}\\u{6F}\\u{72}\\u{74} = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var \\u{69}\\u{6D}\\u{70}\\u{6F}\\u{72}\\u{74} = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "({class});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "({class});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "({\\u0063lass});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "({\\u0063lass});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "({false});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "({false});" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "nul\\u006C: ;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "nul\\u006C: ;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "true: ;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "true: ;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "f\\u0061lse = 0;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "f\\u0061lse = 0;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "tr\\u{75}e;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "tr\\u{75}e;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "n\\u{75}ll;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "n\\u{75}ll;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "class = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "class = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "while = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "while = 1;" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var alias = {br\\u0065ak} = {break: 42};" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var alias = {br\\u0065ak} = {break: 42};" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "var x = ({cl\\u0061ss}) => {};" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "var x = ({cl\\u0061ss}) => {};" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError false "/* \\u{41} */ $DONOTEVALUATE();\nvar enum = 9; // end" := sound (reason := .reservedWord) (by rfl)
example : SyntaxError true "/* \\u{41} */ $DONOTEVALUATE();\nvar enum = 9; // end" := sound (reason := .reservedWord) (by rfl)
example : check false "// café var break;" = none := by rfl
example : check false "var café;" = none := by rfl
example : check false "var \\u{};" = none := by rfl
example : check false "var \\u{0000063}lass;" = none := by rfl
example : check false "var \\u{00_76}ar;" = none := by rfl
example : check false "var cl\\u0ass;" = none := by rfl
example : check false "var \\u0030class;" = none := by rfl
example : check false "var \\u{110000};" = none := by rfl
example : check false "var \\u200D;" = none := by rfl
example : check false "var \\u2E2F;" = none := by rfl
example : check false "var break = 3; /*" = none := by rfl
example : check false "var break = 3; trailing" = none := by rfl
example : check false "var break = 3" = none := by rfl
example : check false "var/*x*/break = 3;" = none := by rfl
example : check false "var\nbreak;" = none := by rfl
example : check false "var cl\\u0061ss\\u0030;" = none := by rfl
example : check false "v\\u0061r class = 1;" = none := by rfl
example : check false "var classxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;" = none := by rfl
example : check false "var \\u0063lass\\u0061;" = none := by rfl
example : check false "\\u0063lassName;" = none := by rfl
example : ¬ SyntaxError false "var let;" :=
  JsProof.Test262.Negative.Names.control (req := ⟨.binding, ⟨"let", false⟩⟩)
    (by rfl) ⟨rfl, (fun h => nomatch h), fun h => nomatch h⟩
example : ¬ SyntaxError true "({eval});" :=
  JsProof.Test262.Negative.Names.control (req := ⟨.reference, ⟨"eval", false⟩⟩)
    (by rfl) ⟨rfl, fun _ => rfl, fun _ h => nomatch h⟩
example : ¬ SyntaxError true "var \\u0061wait;" :=
  JsProof.Test262.Negative.Names.control (req := ⟨.binding, ⟨"await", true⟩⟩)
    (by rfl) ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
#print axioms JsProof.Test262.Negative.Names.control
end JsProof.Test262.Negative.Names
