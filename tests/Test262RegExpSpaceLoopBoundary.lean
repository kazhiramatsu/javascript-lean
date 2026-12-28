import Test262RegExpSpaceLoop
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSpaceLoop.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var k; var pad; var raw; var got;\nvar String = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (String.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_alias : accepted "var k; var got; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_elision : accepted "var k; var pad; var raw; var got;\nvar ws = [9,,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_unary : accepted "var k; var pad; var raw; var got;\nvar ws = [-9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_limit : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<65537; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_start : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=1; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_zero : accepted "var k; var pad; var raw; var got;\nvar ws = [0,9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_guard : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k == 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_control : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {break;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_line : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k\n++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_comment : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k/*\r*/++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_symbol : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k??) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_slot : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(pad);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_regexp : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\s+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_template : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"\"X\"\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_inverted : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) > 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_source : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,got,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_key : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.includes(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_message : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+raw);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}" = false := by kernel_rfl

theorem excluded_tail : accepted "var k; var pad; var raw; var got;\nvar ws = [9,10,];\nfor (k=0; k<11; k++) {\n  if (k === 2) {continue;}\n  if (k === 4) {continue;}\n  raw=String.fromCharCode(k);\n  got=raw.replace(/\\S+/g,\"X\");\n  if (ws.indexOf(k) >= 0) {\n    assert.sameValue(got,raw,\"present \"+k);\n  } else {\n    assert.sameValue(got,\"X\",\"missing \"+k);\n  }\n}\nraw++;" = false := by kernel_rfl

end JsProof.Test262.RegExpSpaceLoop.Boundary

#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_elision
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_unary
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_limit
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_start
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_zero
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_guard
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_control
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_slot
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_regexp
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_inverted
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_source
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpSpaceLoop.Boundary.excluded_tail
