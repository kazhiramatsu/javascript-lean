import Test262IntlIntrinsicRead
import Test262IntlIntrinsicFinish

/-!
The namespace-hook scripts use testIntl.js. The separate prototype profile requires locale data and must actually enter each conditional block. Both use the intrinsic dispatch rather than invoking Intl[name] from the locale method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.Intrinsic (Route)

def verify (p : Bool) (v : Program) := decide (v.prototypeOption = p)

structure Passed (p : Bool) (v : Program) : Prop where
  route : v.prototypeOption = p
  realm : IntlConstruction.Selected v.target.service (before v.target)
  calls : CompletedCalls v.target p
  checked : if p then
      (v.target.guarded = true → enGuard v.target) ∧ Inherited v.target ∧ Completed v.target
    else Tainted v.target ∧ Installed v.target

theorem verified {p v} (ok : verify p v = true) : Passed p v := by
  refine ⟨of_decide_eq_true ok,selected _,completedCalls _ _,?_⟩
  cases p
  · exact ⟨exposed _,installed _⟩
  · exact ⟨fun _ => guardReady _,inherited _,completed _⟩


def Pass (poison : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed poison p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {poison : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify poison p = true) (mode : Bool) : Pass poison mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlIntrinsic
