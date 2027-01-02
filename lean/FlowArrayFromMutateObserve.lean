import FlowArrayFromMutateCompare

/-! Status and phase carry different information. The failure variant
requires the recorded thrown identity and an untouched cursor. -/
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

def position (h : Memory) (xs : Elements) (n : Nat) (done : Bool) :=
  (equal h (iteratorId xs) index (ArrayFrom.index n)).bind fun _ =>
    equal h (iteratorId xs) finished (flag done)

theorem position_iff {xs : Elements} {done : Bool} :
    eval (position h xs n done) = some () ↔ cursor h xs n done = true := by
  rw [position,then_iff,equal_iff,equal_iff,cursor,decide_eq_true_eq]

def inspect (h : Memory) (i : Nat) : IteratorMutate.Program → Code Unit Unit
  | .added .. => (lengths h i control).bind fun _ => IteratorCellsComposition.compare h i control i
  | .deleted _ _ _ expected => shorter h i expected
  | .updated _ _ _ expected => (lengths h i source).bind fun _ => fixed h i expected
  | .identity _ xs => (lengths h i source).bind fun _ =>
      Flow.Series.compile (entry h i) xs
  | .counter xs n _ false => (position h xs (n+1) true).bind fun _ =>
      IteratorCellsComposition.compare h i control i
  | .counter _ _ _ true => .blocked "next must throw"

theorem inspect_iff : eval (inspect h i p) = some () ↔ observed h i p = true := by
  cases p with
  | added => rw [inspect,then_iff,lengths_iff,compare_iff,IteratorMutate.observed,Bool.and_eq_true]
  | deleted => exact shorter_iff
  | updated => rw [inspect,then_iff,lengths_iff,fixed_iff,IteratorMutate.observed,Bool.and_eq_true]
  | identity =>
    rw [inspect,then_iff,lengths_iff,Flow.Linear.Query.every at_iff,IteratorMutate.observed,Bool.and_eq_true]
  | counter xs n base failNext =>
    cases failNext with
    | false => rw [inspect,then_iff,position_iff,compare_iff,IteratorMutate.observed,Bool.and_eq_true]
    | true => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

def untouched (h : Memory) (e : V) : IteratorMutate.Program → Code Unit Unit
  | .counter xs _ _ true => fetch h.extra.error fun j =>
      (position h xs 0 false).bind fun _ =>
      insist (decide (e = .object j)) <|
        insist (decide (h.node j = some {prototype := some IteratorCells.Id.errorProto})) (.done ())
  | _ => .blocked "unexpected throw"

theorem untouched_iff {e : V} :
    eval (untouched h e p) = some () ↔ thrown h e p = true := by
  cases p with
  | counter xs n base failNext =>
    cases failNext with
    | false => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
    | true =>
      rw [untouched,Flow.Linear.Query.lookup,thrown]
      cases h.extra.error with
      | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
      | some j =>
        dsimp only [Bind.bind,Option.bind]
        rw [then_iff,position_iff,require_iff,require_iff,Bool.and_eq_true,
          decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
        exact and_congr Iff.rfl (and_congr Iff.rfl (and_iff_left rfl))
  | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

def observe (p : IteratorMutate.Program) (out : IteratorCells.End) : Code Unit Unit :=
  insist (!out.heap.extra.bad) <| match out.phase,out.status with
  | .complete,.normal (.object i) => inspect out.heap i p
  | .pull .advance,.throwValue e => untouched out.heap e p
  | _,_ => .blocked "unexpected copy completion"

theorem observe_iff : eval (observe p out) = some () ↔ acceptedResult p out = true := by
  rw [observe,require_iff,acceptedResult,Bool.and_eq_true]
  apply and_congr Iff.rfl
  cases out.phase with
  | complete =>
    cases out.status with
    | normal x =>
      cases x with
      | object => exact inspect_iff
      | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
    | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | pull site =>
    cases site with
    | advance =>
      cases out.status with
      | throwValue => exact untouched_iff
      | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
    | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

end JsProof.Test262.IteratorMutateComposition
