import FlowArrayFromMutateSplice

/-! The callback counter uses ordinary strict assignment. The arithmetic
conversion runs on the value read before the write. A later read can
therefore see the increment, even if it is part of the same next call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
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

open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (store_bind resume)

def set (i : ObjectId) (k : Key) (x : V) : Code Memory Unit :=
  .read fun h =>
    (Flow.OrdinaryAccess.strict (dispatch IteratorCells.invoke) i k x
      (.object i) h.nodes.length).bind fun
        | .normal _ => .done ()
        | _ => .blocked "failed strict assignment"

theorem set_eq (i : ObjectId) (k : Key) (x : V) (h : Memory) :
    store (set i k x) h = setValue h i k x := by
  rw [set,Flow.Linear.store_read,store_bind,
    Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.strict_iff (dispatches IteratorCells.invoke) _ _ _ _ _) h,
    setValue]
  apply Flow.Linear.continue_eq
  rintro ⟨answer,t⟩
  cases answer <;> rfl

def increment (i : ObjectId) (k : Key) : Code Memory Nat :=
  (Flow.IndexedRead.read i k).bind fun
  | .primitive (.number old) => fetch (sum old (.ofNat 1)) fun next =>
    (set i k (.primitive (.number next))).bind fun _ => fetch (Objects.Arrays.asLength next) .done
  | _ => .blocked "unsupported counter"

theorem increment_eq (i : ObjectId) (k : Key) (h : Memory) :
    effect (increment i k) h = IteratorMutate.increment h i k := by
  rw [increment,sequence,Flow.IndexedRead.read_effect,IteratorMutate.increment]
  cases Indexed.read h i k with
  | none => rfl
  | some x =>
    cases x with
    | primitive d =>
      cases d with
      | number old =>
        dsimp only [Option.map_some,Bind.bind,Option.bind]
        apply Flow.Linear.lookup_eq
        intro next
        rw [resume,set_eq]
        apply Flow.Linear.continue_eq
        intro
        exact Flow.Linear.lookup_eq (fun _ => rfl)
      | _ => rfl
    | _ => rfl

theorem increased {k : Key} (run : Runs machine (increment i k) h n t) :
    ∃ old new, Indexed.read h i k = some (.primitive (.number old)) ∧
      sum old (.ofNat 1) = some new ∧ Objects.Arrays.asLength new = some n ∧
      Objects.Set IteratorCells.invoke h i k (.primitive (.number new)) (.object i)
        h.nodes.length (.normal true,t) := by
  rw [Flow.Linear.runs_iff,increment_eq] at run
  exact IteratorMutate.increased run

end JsProof.Test262.IteratorMutateComposition
