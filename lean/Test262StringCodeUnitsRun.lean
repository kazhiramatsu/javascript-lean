import Test262StringCodeUnitsCore

/-! A successful strict-disequality guard falls through. The next
guard uses the heap produced by both preceding calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringCodeUnits
open Objects
open StringScripts (World)

structure Row where
  factory : StringCodes.Call
  index : Nat
  expected : Values.Datum
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def run (h : World) : Program → Option World
  | [] => some h
  | r :: rs => do
    let (d,t) ← read h r.factory r.index
    if Harness.strict d r.expected then run t rs else none

inductive Ran : World → Program → World → Prop where
  | done : Ran h [] h
  | more (first : Read h r.factory r.index d t)
      (matchValue : (!Harness.strict d r.expected) = false)
      (tail : Ran t rs u) : Ran h (r :: rs) u

theorem ran (ok : run h rs = some u) : Ran h rs u := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨⟨d,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next yes => exact .more (projected first) (by rw [yes];rfl) (ih rest)
    next => cases rest

def check (p : Program) := (run StringCodes.initial p).isSome
def Verified (p : Program) := ∃ t, Ran StringCodes.initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases e : run StringCodes.initial p with
  | none => rw [check,e] at ok; cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.StringCodeUnits
