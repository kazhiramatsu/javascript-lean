import ObjectJSONWriteRules

/-! Equivalence of the serialization interpreter with the ordered
operational rules for any effects and finite recursion depth. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONWrite
open Values (Text)
open Reviver (Models fact compose)

variable {S A : Type} {ops : Ops S} {visit : Visit S} {write : Write S}

theorem finished (r : Outcome S A) : Models (some r) (fun out => out = r) :=
  fun _ => ⟨fun ok => (Option.some.inj ok).symm, fun eq => congrArg some eq.symm⟩

theorem hook_model (k v s) : Models (hook ops k v s) (Hook ops k v s) := by
  unfold hook Hook
  cases possibleHook v with
  | false => exact finished _
  | true =>
    apply compose (fact _)
    intro method t
    cases method with
    | primitive | symbol => exact finished _
    | object id =>
      dsimp only
      cases ops.callable id with
      | false => exact finished _
      | true => exact fact _

theorem replace_model (filter i k v s) :
    Models (replace ops filter i k v s) (Replace ops filter i k v s) := by
  cases filter with
  | all | list => exact finished _
  | call => exact fact _

theorem unpack_model (v s) : Models (unpack ops v s) (Unpack ops v s) := by
  cases v with
  | object => exact fact _
  | primitive | symbol => exact finished _

theorem prepare_model (filter s i k) :
    Models (prepare ops filter s i k) (Prepare ops filter s i k) := by
  apply compose (fact _)
  intro v t
  apply compose (hook_model _ _ _)
  intro x u
  apply compose (replace_model _ _ _ _ _)
  exact unpack_model

theorem fields_model (filter i array s) :
    Models (fields ops filter i array s) (Fields ops filter i array s) := by
  cases array with
  | true =>
    apply compose (fact _)
    exact fun _ _ => finished _
  | false =>
    cases filter with
    | all | call => exact fact _
    | list => exact finished _

def Implements (write : Write S) (visit : Visit S) :=
  ∀ frame s i key, Models (write frame s i key) (visit frame s i key)

theorem members_model (child : Implements write visit) (inner i array keys s) :
    Models (members write inner i array keys s) (Members visit inner i array keys s) := by
  induction keys generalizing s with
  | nil => exact finished _
  | cons k ks ih =>
    rw [members,Members]
    apply compose (child _ _ _ _)
    intro head t
    apply compose (ih t)
    exact fun _ _ => finished _

theorem gather_model (child : Implements write visit) (frame i array keys s) :
    Models (gather write frame i array keys s) (Gather visit frame i array keys s) := by
  apply compose (members_model child _ _ _ _ _)
  exact fun _ _ => fact _

theorem container_model (child : Implements write visit) (frame i array s) :
    Models (container ops write frame i array s) (Container ops visit frame i array s) := by
  unfold container Container
  cases repeats i frame.stack with
  | true => exact finished _
  | false =>
    apply compose (fields_model _ _ _ _)
    exact gather_model child _ _ _

theorem emit_model (child : Implements write visit) (frame v s) :
    Models (emit ops write frame v s) (Emit ops visit frame v s) := by
  cases v with
  | raw => exact fact _
  | value v =>
    cases v with
    | primitive => exact fact _
    | symbol => exact finished _
    | object i =>
      rw [emit,Emit]
      cases ops.callable i with
      | true => exact finished _
      | false =>
        apply compose (fact _)
        exact container_model child _ _

theorem machine (ops : Ops S) (fuel : Nat) : Implements (run ops fuel) (Trace ops fuel) := by
  induction fuel with
  | zero =>
    intro frame s i k out
    exact ⟨(fun h => by cases h),False.elim⟩
  | succ n ih =>
    intro frame s i k
    rw [run,Trace]
    apply compose (prepare_model _ _ _ _)
    exact emit_model ih frame

theorem run_iff {n frame s i k out} :
    run ops n frame s i k = some out ↔ Trace ops n frame s i k out := machine _ _ _ _ _ _ _

theorem start_iff {n cfg proto s v out} :
    start ops n cfg proto s v = some out ↔ Starts ops n cfg proto s v out := run_iff

theorem unique {n cfg proto s v out out'}
    (one : Starts ops n cfg proto s v out) (two : Starts ops n cfg proto s v out') : out = out' :=
  Option.some.inj ((start_iff.mpr one).symm.trans (start_iff.mpr two))

end JsProof.Objects.JSONWrite
