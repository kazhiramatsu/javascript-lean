import FlowArrayFromCellsObserve
import Test262IteratorMutate

/-! The result length may come from a separately mutated collection.
Check each observed index in the post-copy heap. -/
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

open Flow.Linear.Query (eval then_iff require_iff)
open IteratorCellsComposition (read read_eq size size_eq equal equal_iff each each_iff
  compare_iff entry at_iff length_iff)

def lengths (h : Memory) (i j : ObjectId) :=
  (read h i lengthKey).bind fun x => equal h j lengthKey x

theorem lengths_iff : eval (lengths h i j) = some () ↔ sameLength h i j = true := by
  rw [lengths,Flow.Linear.Query.bind,read_eq,sameLength]
  cases Indexed.read h i lengthKey with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    rw [equal_iff,decide_eq_true_eq]

def values (h : Memory) (i n : Nat) (v : Datum) :=
  insist (decide (n ≤ 10)) (each (fun k => entry h i (k,v)) n)

theorem values_iff : eval (values h i n v) = some () ↔ allValues h i n v = true := by
  rw [values,require_iff,allValues,Bool.and_eq_true]
  exact and_congr Iff.rfl (each_iff fun k => at_iff (k,v))

def fixed (h : Memory) (i : Nat) (v : Datum) :=
  (size h i).bind fun len => values h i len v

theorem fixed_iff : eval (fixed h i v) = some () ↔ constant h i v = true := by
  rw [fixed,Flow.Linear.Query.bind,size_eq,constant]
  cases Indexed.size h i with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some len => exact values_iff

def shorter (h : Memory) (i : Nat) (v : Datum) : Code Unit Unit :=
  (read h control lengthKey).bind fun
    | .primitive (.number n) => fetch (quotient n (.ofNat 2)) fun half =>
      (equal h i lengthKey (.primitive (.number half))).bind fun _ =>
        fetch (Objects.Arrays.asLength half) fun len => values h i len v
    | _ => .blocked "unsupported control length"

theorem shorter_iff : eval (shorter h i v) = some () ↔ halved h i v = true := by
  rw [shorter,Flow.Linear.Query.bind,read_eq,halved]
  cases Indexed.read h control lengthKey with
  | some x =>
    cases x with
    | primitive d =>
      cases d with
      | number len =>
        dsimp only [Bind.bind,Option.bind]
        rw [Flow.Linear.Query.lookup]
        cases quotient len (.ofNat 2) with
        | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
        | some half =>
          dsimp only [Bind.bind,Option.bind]
          rw [then_iff,length_iff,Flow.Linear.Query.lookup]
          cases IteratorCells.sameLength h i (.number half) with
          | false => exact ⟨fun z => (nomatch z.1),fun z => (nomatch z)⟩
          | true =>
            rw [and_iff_right rfl]
            cases Objects.Arrays.asLength half with
            | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
            | some len => exact values_iff
      | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
    | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

end JsProof.Test262.IteratorMutateComposition
