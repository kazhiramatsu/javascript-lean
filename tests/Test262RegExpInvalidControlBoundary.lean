import Test262RegExpInvalidControl
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInvalidControl.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_postfix : accepted "function* pick(){\nfor(let j=33;j<=33;j\n++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_yield_line : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield/*\n*/letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_throw_line : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"[\\\\c\"+letter+\"]\";var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nif(w!==letter&&hit!==null){throw\r\nnew Test262Error(`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}\nhit=rx.exec(\"\\\\\")\nif(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(\"c\")\nif(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}\n}" = false := by kernel_rfl

theorem excluded_adjacent : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"[\\\\c\"+letter+\"]\";var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nif(w!==letter&&hit!==null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(letter);if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}}\nhit=rx.exec(\"\\\\\") if(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(\"c\")\nif(hit===null){throw new Test262Error(`unit ${letter}, pattern ${source}`);}\n}" = false := by kernel_rfl

theorem excluded_substitution : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter.valueOf()}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var rx=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_shadow : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var String=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_wrong_name : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of other()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_division_zero : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%0);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_outside : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(w);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_global : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/g)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}" = false := by kernel_rfl

theorem excluded_trailing : accepted "function* pick(){\nfor(let j=33;j<=33;j++){let letter=String.fromCharCode(j);if(!letter.match(/[A-Z]/)){yield letter;}}\nyield \"\";}\nfor(let letter of pick()){\nvar source=\"\\\\c\"+letter;var rx=new RegExp(source);\nif(letter.length>0){var u=letter.charCodeAt(0);var w=String.fromCharCode(u%32);var hit=rx.exec(w);\nassert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);}\nhit=rx.exec(source.substring(1));assert.sameValue(hit,null,`unit ${letter}, pattern ${source}`);\nhit=rx.exec(source);assert.notSameValue(hit,null,`unit ${letter}, pattern ${source}`);\n}\nthrow 0;" = false := by kernel_rfl

end JsProof.Test262.RegExpInvalidControl.Boundary

#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_yield_line
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_throw_line
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_adjacent
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_substitution
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_division_zero
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_outside
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpInvalidControl.Boundary.excluded_trailing
