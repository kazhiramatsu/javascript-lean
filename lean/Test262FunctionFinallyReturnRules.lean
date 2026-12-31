import Test262FunctionFinallyReturnTerms

/-! Execution of an arbitrary tree is related to the established try and loop judgments. Their determinism gives uniqueness even without a fixed loop budget. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

theorem executed (s : Statement) : Executed s (run s) := by
  induction s with
  | empty => exact .empty
  | ret => exact .ret
  | raise => exact .raise
  | stop => exact .stop
  | skip => exact .skip
  | cleanup a b ha hb => exact .cleanup ha hb (cleanup _ _)
  | handle a h => exact .handle h (caught _)
  | once a h =>
    obtain ⟨n,_,trace⟩ := iteration (run a)
    exact .once h trace
  | marked a h => exact .marked h

theorem same_loop {x r n} (h : TryLoop.Trace (loop x) n false .undef () (r,())) :
    complete x = r := by
  obtain ⟨k,_,trace⟩ := iteration x
  have a := trace.exact (k+n)
  have b := h.exact (k+n)
  rw [ite_eq_left (Nat.le_add_right k n)] at a
  rw [ite_eq_left (Nat.le_add_left n k)] at b
  exact congrArg Prod.fst (Option.some.inj (a.symm.trans b))

theorem executed_iff {s r} : Executed s r ↔ run s = r := by
  constructor
  · intro h
    induction h with
    | empty | ret | raise | stop | skip => rfl
    | cleanup _ _ h a b =>
      rw [run,a,b]
      exact congrArg Prod.fst ((cleanup _ _).deterministic h)
    | handle _ h a =>
      rw [run,a]
      exact congrArg Prod.fst ((caught _).deterministic h)
    | once _ h a => rw [run,a]; exact same_loop h
    | marked _ a => rw [run,a]
  · rintro rfl
    exact executed _

end JsProof.Test262.FunctionFinallyReturn
