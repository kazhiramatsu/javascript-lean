import Test262DynamicNativePromise
import FlowLinear

/-!
Validate the actual promise-table address before comparing the fixed
realm's prototype and constructor identities. The native object view
is shared by all existing promises, independently of the job type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.NativePromise
open Test262 Test262.DynamicNativePromise
open Async (State)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch insist)
variable {α : Type} {s t : State α} {id n : Nat} {ctor : Bool}

def check (id : Nat) (ctor : Bool) : Code (State α) Nat :=
  .read fun tasks =>
    fetch (tasks.lookup id) fun _ =>
      fetch (sameConstructor id) fun reused =>
        insist (decide (reused = id)) <|
          fetch prototype fun actual =>
            fetch (field 4 "prototype") fun expected =>
              insist (decide (actual = expected)) <|
                if ctor then fetch (field 0 "constructor") fun c =>
                  insist (decide (c = 4)) (.done 3)
                else .done 2

theorem check_eq : effect (check id ctor) s =
    (inspect s id ctor).map (fun count => (count,s)) := by
  rw [check,effect,inspect,resolve]
  cases s.lookup id with
  | none => rfl
  | some =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    have same : sameConstructor id = some id := rfl
    rw [same]
    dsimp only [fetch,insist,guard,Option.bind_some]
    rw [ite_eq_left (decide_eq_true (rfl : id = id)),ite_eq_left (rfl : id = id)]
    cases ctor <;> rfl

theorem check_iff : Runs machine (check id ctor) s n t ↔
    inspect s id ctor = some n ∧ s = t := by
  rw [Flow.Linear.runs_iff,check_eq]
  cases inspect s id ctor with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some => exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

theorem observed_iff :
    Runs machine (check id ctor) s (if ctor then 3 else 2) s ↔ Observed s id := by
  constructor
  · intro ran
    cases h : s.lookup id with
    | none =>
      have ok := (check_iff.mp ran).1
      rw [inspect,resolve,h] at ok
      cases ok
    | some => exact available h
  · intro seen
    exact check_iff.mpr ⟨seen.checked ctor,rfl⟩

end JsProof.JSCert.Registered.NativePromise
