import Test262RegExpNameEvalCall

/-! Every assertion gets a fresh callback and a fresh parse error.
The next assertion runs in the extended original caller's realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameEval
open Objects
open Values (Text)
open StringScripts (World)
open RegExpInvalid (syntaxPrototype)

abbrev Program := List Text

def all (h : World) : Program → Bool
  | [] => true
  | s :: xs => checkOne h s && all (next h).2 xs

inductive Run : World → Program → World → Prop
  | done : Run h [] h
  | more : One h s → Run (next h).2 xs t → Run h (s :: xs) t

theorem ran (ok : all h xs = true) : ∃ t, Run h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done⟩
  | cons s xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,trace⟩ := ih rest
    exact ⟨t,.more (checked one) trace⟩

theorem Run.preserves (ok : Run h xs t) (prior : h.node i = some o) : t.node i = some o := by
  induction ok with
  | done => exact prior
  | more _ _ ih => exact ih (kept prior)

theorem Run.separate (trace : Run (next h).2 xs t) : (next h).1 ≠ (next t).1 := by
  intro same
  have hit := trace.preserves ((arrow h).2.node_allocate (RegExpFault.fault syntaxPrototype))
  change t.node (next h).1 = some _ at hit
  rw [same,fresh] at hit
  cases hit

def check := all JsProof.Test262.RegExpLine.initial
def Verified (p : Program) := ∃ t, Run JsProof.Test262.RegExpLine.initial p t
theorem verified (ok : check p = true) : Verified p := ran ok

end JsProof.Test262.RegExpNameEval
