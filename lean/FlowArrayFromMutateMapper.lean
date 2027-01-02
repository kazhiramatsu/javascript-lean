import FlowArrayFromMutateChange

/-! The mapper sees the current value after binding the callback index.
Additions, deletions and replacements thread the intervening edits
through to the next frame. -/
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

open Flow.Linear (resume)

def checked (i : Nat) (x : V) (next : Code Memory V) :=
  (Flow.IndexedRead.check source (indexKey i) x).bind fun _ => next

theorem checked_eq (i : Nat) (x : V) (next : Code Memory V) (h : Memory) :
    effect (checked i x next) h =
      ((guard (decide (Indexed.read h source (indexKey i) = some x)) : Option Unit) >>=
        fun _ => effect next h) := by
  have entered : store (Flow.IndexedRead.check source (indexKey i) x) h =
      if Indexed.read h source (indexKey i) = some x then some h else none := by
    apply Option.ext
    intro t
    rw [← Flow.Linear.store_iff,Flow.IndexedRead.check_iff]
    by_cases valid : Indexed.read h source (indexKey i) = some x
    · rw [ite_eq_left valid,and_iff_right valid,Option.some.injEq]
    · rw [ite_eq_right valid]
      exact ⟨fun z => False.elim (valid z.1),fun z => (nomatch z)⟩
  rw [checked,resume,entered]
  by_cases valid : Indexed.read h source (indexKey i) = some x
  · rw [ite_eq_left valid,decide_eq_true valid]; rfl
  · rw [ite_eq_right valid,decide_eq_false valid]; rfl

def mapped (p : IteratorMutate.Program) (i : Nat) (x : V) : Code Memory V :=
  match p with
  | .added .. => checked i x (append i)
  | .deleted _ _ answer _ => checked i x (splice.bind fun _ => .done (.primitive answer))
  | .updated _ write current _ => (update i write).bind fun _ =>
    insist (decide (x = .primitive current)) (.done x)
  | .identity .. => checked i x (.done x)
  | .counter .. => .blocked "counter has no mapper"

theorem mapped_eq (p : IteratorMutate.Program) (i : Nat) (x : V) (h : Memory) :
    effect (mapped p i x) h = IteratorMutate.mapped p h i x := by
  cases p with
  | added => rw [mapped,checked_eq,append_eq,IteratorMutate.mapped]
  | deleted =>
    rw [mapped,checked_eq,resume,splice_store,IteratorMutate.mapped]
    rfl
  | updated =>
    rw [mapped,resume,update_eq,IteratorMutate.mapped]
    apply Flow.Linear.continue_eq
    intro
    rw [Flow.Linear.test]
    rfl
  | identity => rw [mapped,checked_eq,IteratorMutate.mapped]; rfl
  | counter => rfl

def callback (p : IteratorMutate.Program) (self x k : V) : Code Memory V :=
  insist (decide (self = p.self)) <|
    (increment global counterKey).bind fun i =>
      insist (decide (k = ArrayFrom.index i)) (mapped p i x)

theorem callback_eq (p : IteratorMutate.Program) (self x k : V) (h : Memory) :
    effect (callback p self x k) h = IteratorMutate.callback p h self [x,k] := by
  rw [callback,Flow.Linear.test,IteratorMutate.callback]
  apply Flow.Linear.continue_eq
  intro
  rw [sequence,increment_eq]
  apply Flow.Linear.continue_eq
  rintro ⟨idx,t⟩
  rw [Flow.Linear.test,mapped_eq]

theorem mapped_iff {self x k result : V} :
    Runs machine (callback p self x k) h result t ↔
      callMap p mapFn self [x,k] h = (.normal result,t) := by
  rw [Flow.Linear.runs_iff,callback_eq,callMap,ite_eq_left rfl]
  cases IteratorMutate.callback p h self [x,k] with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some pair =>
    obtain ⟨value,last⟩ := pair
    rw [Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
    exact and_congr ⟨fun z => by cases z; rfl,fun z => by cases z; rfl⟩ Iff.rfl

end JsProof.Test262.IteratorMutateComposition
