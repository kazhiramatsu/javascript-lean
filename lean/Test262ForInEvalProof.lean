import Test262ForInEvalProgram

/-!
A successful check entails the entire inner execution. It also
establishes that direct eval returned the final accumulator, that the
index variable has the correct visibility for this particular Script
mode and that every search was reached and found its needle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (Atom num)
open ForInReturn (Trace Body Outcome)

def Observed (strict : Bool) (p : Program) : Prop :=
  ∃ r, TimeBound p r ∧ r.keys ≠ [] ∧ r.keys.Nodup ∧
    r.exit = .normal (some (.text r.heap.extra.output)) ∧
    (writes (initial strict p.declares) r.keys).read = r.heap.extra.index ∧
    (writes (initial strict p.declares) r.keys).outer =
      survives strict p.declares r.heap.extra.index ∧
    (series p.rhs.join r.heap.extra.output p.queries).2 = p.queries ∧
    ∀ q ∈ p.queries, ∃ i, Objects.Strings.Occurrence.At r.heap.extra.output q i

theorem check_iff {p : Program} (strict : Bool) : check p = true ↔ Observed strict p := by
  constructor
  · intro ok
    rw [check] at ok
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some r =>
      rw [ran,Option.any,Bool.and_eq_true] at ok
      have starts : r.keys ≠ [] := by
        intro bad
        rw [bad] at ok
        cases ok.1
      have timed := run_iff.mp ran
      obtain ⟨h,n,init,le,steps⟩ := timed
      obtain ⟨_,unique,exit,_⟩ := nonempty steps starts
      obtain ⟨read,outer⟩ := replay_bindings steps starts strict p.declares
      have every := (valid_iff exit).mp ok.2
      exact ⟨r,⟨h,n,init,le,steps⟩,starts,unique,exit,read,outer,
        all_calls (success.mpr every),every⟩
  · rintro ⟨r,timed,starts,_,exit,_,_,_,every⟩
    rw [check,run_iff.mpr timed,Option.any,Bool.and_eq_true]
    refine ⟨?_,(valid_iff exit).mpr every⟩
    cases keys : r.keys with
    | nil => exact False.elim (starts keys)
    | cons => rfl

end JsProof.Test262.ForInEval
