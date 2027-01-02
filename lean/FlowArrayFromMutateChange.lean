import FlowArrayFromMutateIncrement

/-! Appending to the ordinary array-like object leaves its original
length property intact. In-place replacement reads a fresh length and
touches only the following array entry when that index exists. -/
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

open Objects.Arrays (asLength)
open Flow.Linear (resume)

def append (i : Nat) : Code Memory V :=
  (Flow.IndexedRead.read global (key "originalLength")).bind fun
  | .primitive (.number len) =>
    fetch (sum len (.ofNat i)) fun pos =>
    fetch (asLength pos) fun k =>
    fetch (product (.ofNat 2) (.ofNat i)) fun even =>
    fetch (sum even (.ofNat 1)) fun odd =>
      (set source (indexKey k) (.primitive (.number odd))).bind fun _ =>
        Flow.IndexedRead.read source (indexKey i)
  | _ => .blocked "missing original length"

theorem append_eq (i : Nat) (h : Memory) :
    effect (append i) h = IteratorMutate.append h i := by
  rw [append,sequence,Flow.IndexedRead.read_effect,IteratorMutate.append]
  cases Indexed.read h global (key "originalLength") with
  | none => rfl
  | some x =>
    cases x with
    | primitive d =>
      cases d with
      | number len =>
        dsimp only [Option.map_some,Bind.bind,Option.bind]
        apply Flow.Linear.lookup_eq
        intro pos
        apply Flow.Linear.lookup_eq
        intro k
        apply Flow.Linear.lookup_eq
        intro even
        apply Flow.Linear.lookup_eq
        intro odd
        rw [resume,set_eq]
        apply Flow.Linear.continue_eq
        intro t
        rw [Flow.IndexedRead.read_effect]
        cases Indexed.read t source (indexKey i) <;> rfl
      | _ => rfl
    | _ => rfl

def update (i : Nat) (x : Datum) : Code Memory Unit :=
  .read fun h =>
    (isolate () (IteratorCellsComposition.size h source)).bind fun result =>
      if i+1 < result.1 then Flow.FromPlan.normal (put source (indexKey (i+1)) (.primitive x))
      else .done ()

theorem update_eq (i : Nat) (x : Datum) (h : Memory) :
    store (update i x) h = IteratorMutate.update h i x := by
  rw [update,Flow.Linear.store_read,Flow.Linear.store_bind,Flow.Linear.isolate_eq,
    Flow.Linear.Query.result,IteratorCellsComposition.size_eq,IteratorMutate.update]
  cases Indexed.size h source with
  | none => rfl
  | some n =>
    dsimp only [Option.map_some,Bind.bind,Option.bind]
    by_cases small : i+1 < n
    · rw [ite_eq_left small,ite_eq_left small,Flow.FromPlan.normal,
        Flow.Linear.store_bind,put_eq]
      apply Flow.Linear.continue_eq
      rintro ⟨answer,t⟩
      cases answer <;> rfl
    · rw [ite_eq_right small,ite_eq_right small]; rfl

theorem splice_store (h : Memory) : store splice h = IteratorMutate.splice h := by
  apply Option.ext
  intro t
  rw [← Flow.Linear.store_iff,splice_iff]

end JsProof.Test262.IteratorMutateComposition
