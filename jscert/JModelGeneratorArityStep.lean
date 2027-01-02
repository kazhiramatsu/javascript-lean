import JModelGeneratorData
import FlowMetadataFile
import Test262GeneratorArity

/-!
Use metadata requests for declarations and name probes. Length checks
resolve the site in the current realm and read its own slot. The
expected count ignores rest parameters and stops at the first default.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorCount
open Flow (Plan plain Runs)
open Objects Test262 GeneratorArity
open GeneratorMeta (key num)
open FunctionMetadataComposition (Code lower)

def count (n : Nat) : Objects.Value → Code Unit
  | .object i => .read fun s =>
    if GeneratorData.load s.h i (key "length") 1 = some (num n)
    then .done () else .blocked "unexpected function length"
  | _ => .blocked "invalid function value"

def step : Observation → Code Unit
  | .name sig q => .send (verifyName sig q)
  | .length q n =>
    if Defaults.arity q.sig.formals.ordinary = n then
      (Plan.action (fun s => q.path.eval s []) "unresolved function").bind (count n)
    else .blocked "incorrect static parameter count"

variable {call : Calls Classes.Memory} {s t : FunctionMetadata.State}
    {n : Nat} {v : Objects.Value} {x : Observation}

theorem length_seen : Runs (plain (lower call)) (count n v) s () t ↔
    ∃ i, v = .object i ∧ (∀ hook, Get hook s.h i (key "length") (.object i) 1
      (.normal (num n),s.h)) ∧ s = t := by
  cases v with
  | primitive | symbol =>
    exact ⟨fun h => (by cases h),fun ⟨_,bad,_⟩ => by cases bad⟩
  | object i =>
    rw [count,Runs.read_iff]
    split <;> rename_i hit
    · constructor
      · intro h; cases h; exact ⟨_,rfl,GeneratorData.getter_independent.mp hit,rfl⟩
      · rintro ⟨_,_,_,rfl⟩; exact .done
    · constructor
      · intro h; cases h
      · rintro ⟨_,eq,read,_⟩
        cases eq
        exact False.elim (hit (GeneratorData.getter_independent.mpr read))

theorem saw : Runs (plain (lower call)) (step x) s () t ↔ Saw s x t := by
  cases x with
  | name sig q =>
    rw [step,Runs.send_iff]
    constructor
    · exact fun h => .name (FunctionMetadataComposition.step_iff.mp h.2)
    · intro h
      cases h with
      | name ok => exact ⟨trivial,FunctionMetadataComposition.step_iff.mpr ok⟩
  | length q n =>
    rw [step]
    split <;> rename_i same
    · rw [Runs.bind_iff]
      constructor
      · rintro ⟨_,_,site,seen⟩
        obtain ⟨_,rfl,read,rfl⟩ := length_seen.mp seen
        exact .length (count_iff.mpr same) (Runs.action_iff.mp site) read
      · intro h
        cases h with
        | length _ site read =>
          exact ⟨_,_,Runs.action_iff.mpr site,length_seen.mpr ⟨_,rfl,read,rfl⟩⟩
    · constructor
      · intro h; cases h
      · intro h
        cases h with
        | length expected _ _ => exact False.elim (same expected.unique)

end JsProof.JSCert.Registered.GeneratorCount
