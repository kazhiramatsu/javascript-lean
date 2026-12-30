import Test262RegExpOwnGroupsDictionary

/-! Named strings are read directly. When indices are requested,
the array literal is created before reading the property and the
helper checks the length and both elements of the actual pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpOwnGroups
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpReferences (agrees Agrees agreement)
open RegExpGroupView (child accessed Child range)

inductive Expect where
  | text (s : Text)
  | pair (a b : Nat)
  deriving Lean.ToExpr

def checkValue (g : ObjectId) (k : Key) (h : World) : Expect → Option World
  | .text s => do
    guard (ownData h g k (.primitive (.text s)))
    return h
  | .pair a b => do
    let (i,t) ← RegExpReferences.left h (.literal (range a b))
    let j ← child t g k
    guard (ownData t g k (.object j) && agrees t j i)
    return t

inductive Inspected (g : ObjectId) (k : Key) (h : World) : Expect → World → Prop where
  | text : OwnData h g k (.primitive (.text s)) → Inspected g k h (.text s) h
  | pair : RegExpReferences.Left h (.literal (range a b)) i t → Child t g k j →
      OwnData t g k (.object j) → Agrees t j i → Inspected g k h (.pair a b) t

theorem inspected (ok : checkValue g k h z = some t) : Inspected g k h z t := by
  cases z with
  | text =>
    obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .text (seen (GeneratorMeta.guarded yes))
  | pair a b =>
    rw [checkValue] at ok
    cases made : RegExpReferences.left h (.literal (range a b)) with
    | none => rw [made] at ok;cases ok
    | some z =>
      obtain ⟨i,u⟩ := z
      rw [made] at ok
      obtain ⟨_,init,more⟩ := Assign.bind_some_iff.mp ok
      cases init
      obtain ⟨j,field,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp more
      cases last
      obtain ⟨own,correct⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded yes)
      exact .pair (RegExpReferences.left_done made) (accessed field) (seen own) (agreement correct)

end JsProof.Test262.RegExpOwnGroups
