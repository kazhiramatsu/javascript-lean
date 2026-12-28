import Test262RegExpTextCollectMapper
import Test262RegExpTextMatchRead

/-! The nested comparison returns undefined to the outer SameValue
assertion. A length-only check reads the array but does not replace
any earlier evaluation or inspect only a computed count. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open RegExpGroupView (checkArray ComparedTo compared)
open StringScripts (World)
open Values (Datum Number)

inductive Expected where
  | array (values : List Datum)
  | length (n : Nat)
  deriving Lean.ToExpr

def inspect (h : World) (i : ObjectId) : Expected → Option World
  | .array xs => do
    let t ← checkArray h i xs
    if undefSite.check t && Harness.same .undef .undef then some t else none
  | .length n =>
    if RegExpExecArguments.read h i Assign.lengthKey (.number (.ofNat n)) then some h else none

inductive Observed (h : World) (i : ObjectId) : Expected → World → Prop where
  | array : ComparedTo h i xs t → undefSite.Read t → Harness.same .undef .undef = true →
      Observed h i (.array xs) t
  | length : RegExpExecArguments.Saw h i Assign.lengthKey (.number (.ofNat n)) →
      Observed h i (.length n) h

theorem observed (ok : inspect h i e = some t) : Observed h i e t := by
  cases e with
  | array xs =>
    rw [inspect] at ok
    obtain ⟨u,comparison,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next yes =>
      cases done
      obtain ⟨found,checked⟩ := Bool.and_eq_true_iff.mp yes
      exact .array (compared comparison) (undefSite.read found) checked
    next => cases done
  | length n =>
    rw [inspect] at ok
    split at ok
    next yes => cases ok;exact .length (RegExpExecArguments.saw yes)
    next => cases ok

end JsProof.Test262.RegExpTextCollect
