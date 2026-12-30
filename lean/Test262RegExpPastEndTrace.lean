import Test262RegExpPastEndEffects

/-! Write all three cursors before calling any exec. Check the three
post-state cursors only after the final call. The same three identities
can be reused for arbitrary sequences of out-of-range binary64 values. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)

def Zeroes (h : World) :=
  ∀ p : Site, Get getter h p.id lastKey (.object p.id) 3 (.normal (number .posZero),h)

theorem cleared (tail : List Object) : Zeroes (stable tail) := by
  intro p
  cases p <;> exact get_iff.mpr rfl

def Cycle (s : Text) (v : Number) (h t : World) :=
  ∃ a b c d e, Assigned .g v h a ∧ Assigned .y v a b ∧ Assigned .gy v b c ∧
    Miss .g s v c d ∧ Miss .y s v d e ∧ Miss .gy s v e t ∧ Zeroes t

theorem cycle (tail : List Object) {s : Text} {v : Number} (small : Text.Representable s)
    (past : s.length < toLength (truncate v)) : Cycle s v (stable tail) (stable tail) := by
  let z := Number.posZero
  have left := (global tail v v v v).2
  have center := (sticky tail z v v v).2
  have right := (both tail z z v v).2
  exact ⟨realm tail v z z,realm tail v v z,realm tail v v v,realm tail z v v,realm tail z z v,
    (global tail z z z v).1,(sticky tail v z z v).1,(both tail v v z v).1,
    miss small past left.1 left.2,miss small past center.1 center.2,
    miss small past right.1 right.2,cleared tail⟩

inductive Cycles (s : Text) : World → List Number → World → Prop where
  | done : Cycles s h [] h
  | next : Cycle s v h u → Cycles s u vs t → Cycles s h (v :: vs) t

theorem repeated (tail : List Object) (s : Text) (vs : List Number) (valid : Text.Representable s)
    (past : ∀ v ∈ vs, s.length < toLength (truncate v)) : Cycles s (stable tail) vs (stable tail) := by
  induction vs with
  | nil => exact .done
  | cons v vs ih =>
    exact .next (cycle tail valid (past v (.head _))) (ih (fun w h => past w (.tail _ h)))

theorem required (proof : Cycles s h (v :: vs) t) :
    s.length < toLength (truncate v) := by
  cases proof with
  | next step _ =>
    obtain ⟨_,_,_,_,_,_,_,_,first,_⟩ := step
    exact first.passed

end JsProof.Test262.RegExpPastEnd
