import FlowArrayFromMutateIncrement

/-! The val getter advances the counter before deciding whether this
result is terminal. Get(isDone) must observe the updated heap. The
projection's unsupported flag is distinct from a mapper exception. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}

open Flow.OrdinaryAccess (Dispatcher Dispatches)

def mark (n i j : Nat) : Code Memory Unit :=
  if j > n then set i finished (flag true) else .done ()

theorem mark_eq (n i j : Nat) (h : Memory) :
    store (mark n i j) h = if j > n then setValue h i finished (flag true) else some h := by
  unfold mark
  by_cases endOfRange : j > n
  · rw [ite_eq_left endOfRange,ite_eq_left endOfRange,set_eq]
  · rw [ite_eq_right endOfRange,ite_eq_right endOfRange]; rfl

def getter (n base i : Nat) : Code Memory V :=
  (increment i index).bind fun j =>
  (mark n i j).bind fun _ =>
  (Flow.IndexedRead.read i index).bind fun
  | .primitive (.number count) => fetch (Compound.ArithmeticNumber.run (.ofNat base) count .shl)
      fun r => .done (.primitive (.number r))
  | _ => .blocked "unsupported counter value"

theorem getter_eq (n base i : Nat) (h : Memory) :
    effect (getter n base i) h = IteratorMutate.getter n base h i := by
  rw [getter,sequence,increment_eq,IteratorMutate.getter]
  apply Flow.Linear.continue_eq
  rintro ⟨j,t⟩
  rw [Flow.Linear.resume,mark_eq]
  dsimp only
  split <;> apply Flow.Linear.continue_eq <;> intro u
  all_goals
    rw [sequence,Flow.IndexedRead.read_effect]
    cases Indexed.read u i index with
    | none => rfl
    | some x =>
      cases x with
      | primitive d =>
        cases d with
        | number count => exact Flow.Linear.lookup_eq (fun _ => rfl)
        | _ => rfl
      | _ => rfl
def failed : Code Memory (Objects.Completion V) :=
  .read fun h => .write {h with extra := {h.extra with bad := true}} (.done .typeError)

def fire (n base : Nat) : Dispatcher IteratorCells.State Empty Empty :=
  fun fn self args =>
    if fn = getterFn ∧ args = [] then
      match self with
      | .object i => Flow.Linear.onBlocked
        ((getter n base i).bind fun x => .done (.normal x)) failed
      | _ => failed
    else failed

theorem dispatches (n base : Nat) : Dispatches machine (fire n base) (readHook n base) := by
  intro fn self args h result t
  rw [Flow.Linear.runs_iff]
  dsimp only [fire,readHook]
  by_cases valid : fn = getterFn ∧ args = []
  · rw [ite_eq_left valid,ite_eq_left valid]
    cases self with
    | object i =>
      dsimp only
      rw [Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,sequence,getter_eq]
      cases IteratorMutate.getter n base h i <;> rfl
    | _ => rfl
  · rw [ite_eq_right valid,ite_eq_right valid]; rfl

end JsProof.Test262.IteratorMutateComposition
