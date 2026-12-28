import ObjectRegExpQuotationExec
import Test262RegExpSourceRealm

/-! An ordinary RegExp.prototype.test call dynamically reads exec.
The input is already a string primitive. Changing the compiled body
to an equivalent matcher preserves both the result and the heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open RegExpCore (Code)
open RegExpQuotation (Same)
open RegExpSteps (ops)
open RegExpCursor (Context Method invoke argument Invoked)
open StringScripts (World)
open StringMatchIterator (builtinExec)

variable {p q : Code} {i : ObjectId} {h : World} {s : Text}

theorem test (p : Code) (valid : Text.Representable s)
    (read : (Method.exec.lookup i).Read h) :
    RegExpUnit.test (Context.mk i p).library h (.object i) (Strings.Composition.text s) =
    Outcome.after (RegExpCore.run ops p h i s)
      fun answer t => some (.normal answer.isSome,t) := by
  let c := Context.mk i p
  have lookup : RegExpExec.Read (RegExpCore.dispatch ops c.slots builtinExec) h i RegExpExec.execKey
      (.normal (.object builtinExec),h) := read
  refine (RegExpCore.test_agrees valid c.branded lookup).trans ?_
  rw [RegExpCore.exec,c.branded,Strings.Composition.as_text valid]
  rfl

theorem identical (eq : Same p q) (valid : Text.Representable s)
    (read : (Method.exec.lookup i).Read h) :
    invoke ⟨i,p⟩ .test h (argument s) = invoke ⟨i,q⟩ .test h (argument s) := by
  have same : RegExpUnit.test (Context.mk i p).library h (.object i) (Strings.Composition.text s) =
      RegExpUnit.test (Context.mk i q).library h (.object i) (Strings.Composition.text s) := by
    rw [test p valid read,test q valid read,eq.execute]
  rw [invoke,invoke]
  split
  · change Outcome.after (RegExpUnit.test _ h (.object i) (Strings.Composition.text s)) _ =
      Outcome.after (RegExpUnit.test _ h (.object i) (Strings.Composition.text s)) _
    rw [same]
  · rfl

end JsProof.Test262.RegExpQuote
