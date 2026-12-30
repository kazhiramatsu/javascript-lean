import Test262StringSplitEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitEval.Wrong

open Objects
open PrimitiveHome (key)

private def checked (s : String) : Option Bool := do
  let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .text subject :: .dot :: .word "split" :: .lp :: rest ← lex (bytes s) | none
  let (separator,.rp :: tail) ← selector rest | none
  if let .named := separator then none else
    let (k,other) ← match tail with
      | .dot :: .word "length" :: .comma :: xs => some (Assign.lengthKey,xs)
      | .lb :: .decimal n :: .rb :: .comma :: xs => some (Assign.indexKey n,xs)
      | _ => none
    let (expected,[.rp,.semi]) ← value other | none
    let (i,h) ← run [] ⟨subject,separator,.undef⟩
    return RegExpExecArguments.read h i k expected

theorem wrong_index : checked r#"assert.sameValue('pxr'.split(/(x)/)[1], 'r');"# = some false := by kernel_rfl
theorem wrong_look : checked r#"assert.sameValue('kvk'.split(/(?=k)/)[0], 'k');"# = some false := by kernel_rfl
theorem wrong_star : checked r#"assert.sameValue('pxr'.split(/x*?/).length, 2);"# = some false := by kernel_rfl
theorem wrong_absent : checked r#"assert.sameValue('pq'.split(/(z)?/)[1], '');"# = some false := by kernel_rfl
theorem wrong_plain : checked r#"assert.sameValue('pxr'.split('x')[1], 'p');"# = some false := by kernel_rfl
theorem wrong_number : checked r#"assert.sameValue('p1r'.split(1)[0], 'r');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_index
#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_look
#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_star
#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_absent
#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_plain
#print axioms JsProof.Test262.StringSplitEval.Wrong.wrong_number

end JsProof.Test262.StringSplitEval.Wrong
