import Test262YieldSpreadSyntax
import Test262PrivateGeneratorArray
import ObjectCopyData
import ObjectArguments
import IteratorSpread

/-!
The target identity is reserved before operand evaluation. Dense array sources admit a pure iterator, whose exact exhaustion point follows by induction. Ordinary object spreads call the full CopyDataProperties machine. The observer cannot mutate operands between built-in iterator steps.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

abbrev Cells := List V

structure Data where
  heap : Classes.Store := Classes.empty
  arrays : List ObjectId := []
  plain : List ObjectId := []
  deriving Repr

def Data.reserveArray (d : Data) : ObjectId × Data :=
  let i := d.heap.nodes.length
  (i,{d with heap := Classes.PrivateGenerator.arrayFactory.reserve d.heap, arrays := i :: d.arrays})

def Data.reserveObject (d : Data) : ObjectId × Data :=
  let (i,h) := d.heap.allocate {}
  (i,{d with heap := h, plain := i :: d.plain})

def Data.array (d : Data) (vs : List Datum) : Option (ObjectId × Data) := do
  let (i,h) ← Classes.PrivateGenerator.materialize d.heap vs
  return (i,{d with heap := h, arrays := i :: d.arrays})

def Data.field (d : Data) (i : ObjectId) (k : String) (value : Datum) : Option Data := do
  let (.normal true,h) ← Copy.create d.heap i (.string (units k)) (.primitive value) | none
  return {d with heap := h}

def Data.fields (i : ObjectId) : Data → List (String × Datum) → Option Data
  | d,[] => some d
  | d,(k,v) :: tail => do Data.fields i (← d.field i k v) tail

def Data.object (d : Data) (entries : List (String × Datum)) : Option (ObjectId × Data) := do
  let (i,t) := d.reserveObject
  return (i,← t.fields i entries)

def snapshot (o : Object) : Nat → Nat → Option Cells
  | _,0 => some []
  | i,n+1 => do
    let .data v .. ← o.own (Assign.indexKey i) | none
    return v :: (← snapshot o (i+1) n)

def Data.dense (d : Data) (source : ObjectId) : Option Cells := do
  guard (d.arrays.contains source)
  let o ← d.heap.node source
  let (length,_) ← Arrays.lengthOf o
  guard (length ≤ 64)
  snapshot o 0 length

def arrayOps : Spread.Ops Cells Unit Unit Unit (Option V) V where
  method := fun xs => (.ok (),xs)
  iterator := fun xs _ => (.ok (),xs)
  capture := fun xs _ => (.ok (),xs)
  advance := fun xs _ _ => (.ok xs.head?,xs.tail)
  done := fun xs v => (.ok v.isNone,xs)
  value := fun xs v => (.ok (v.getD .undef),xs)

def arrayRecord : Spread.Record Unit Unit := ⟨(),()⟩

theorem visit_dense (vs : Cells) :
    Spread.Visits arrayOps arrayRecord vs ⟨.exhausted,[],vs⟩ := by
  induction vs with
  | nil => exact .stop rfl
  | cons v vs ih => exact .item rfl ih

theorem spread_dense (vs : Cells) : Spread.Expands arrayOps vs ⟨.exhausted,[],vs⟩ :=
  .ready rfl (visit_dense vs)

theorem exact_array (vs : Cells) :
    Spread.expand arrayOps vs (vs.length + 1) = some ⟨.exhausted,[],vs⟩ :=
  (spread_dense vs).run (Nat.lt_succ_self _)

def Data.commit (d : Data) (i : ObjectId) (vs : Cells) : Option Data := do
  let _ ← d.heap.node i
  let o ← Arrays.literal none (vs.map some)
  return {d with heap := d.heap.setNode i o}

def Data.spreadArray (d : Data) (i : ObjectId) (v : V) : Option Data := do
  let .object j := v | none
  guard (d.arrays.contains i && i != j)
  let xs ← d.dense j
  let some ⟨.exhausted,_,out⟩ := Spread.expand arrayOps xs (xs.length+1) | none
  d.commit i out

def copyOps : Assign.Ops Classes.Memory :=
  Assign.ordinary (fun _ _ _ h => (.typeError,h))

def Data.copyable (d : Data) (i : ObjectId) : V → Bool
  | .object j => i != j && d.plain.contains j
  | .primitive .null | .primitive .undef => true
  | _ => false

def Data.spreadObject (d : Data) (i : ObjectId) (v : V) : Option Data := do
  guard (d.plain.contains i && d.copyable i v)
  let r ← Copy.run copyOps d.heap i v []
  let .normal () := r.result | none
  return {d with heap := r.heap}

def ArraySpread (d : Data) (i : ObjectId) (v : V) (after : Data) : Prop :=
  ∃ j xs, v = .object j ∧ (d.arrays.contains i && i != j) = true ∧
    d.dense j = some xs ∧ Spread.Expands arrayOps xs ⟨.exhausted,[],xs⟩ ∧
    d.commit i xs = some after

def ObjectSpread (d : Data) (i : ObjectId) (v : V) (after : Data) : Prop :=
  (d.plain.contains i && d.copyable i v) = true ∧
    ∃ r, Copy.Copies copyOps d.heap i v [] r ∧ r.result = .normal () ∧
      after = {d with heap := r.heap}

theorem array_spread {d i v after} (ok : Data.spreadArray d i v = some after) :
    ArraySpread d i v after := by
  cases v with
  | primitive | symbol => cases ok
  | object j =>
    rw [Data.spreadArray] at ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨xs,read,ok⟩ := unpack ok
    refine ⟨j,xs,rfl,allowed valid,read,spread_dense xs,?_⟩
    rw [exact_array] at ok
    exact ok

theorem array_spread_run {d i v after} (ran : ArraySpread d i v after) :
    Data.spreadArray d i v = some after := by
  obtain ⟨j,xs,rfl,valid,read,_,done⟩ := ran
  have allowed' : (guard (d.arrays.contains i && i != j) : Option Unit) = some () := by
    rw [valid]; rfl
  rw [Data.spreadArray]
  refine repack allowed' ?_
  refine repack read ?_
  rw [exact_array]
  exact done

theorem object_spread {d i v after} (ok : Data.spreadObject d i v = some after) :
    ObjectSpread d i v after := by
  rw [Data.spreadObject] at ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨r,ran,ok⟩ := unpack ok
  refine ⟨allowed valid,r,Copy.copies_iff.mp ran,?_⟩
  cases h : r.result with
  | normal u => cases u; rw [h] at ok; cases ok; exact ⟨rfl,rfl⟩
  | _ => rw [h] at ok; cases ok

theorem object_spread_run {d i v after} (ran : ObjectSpread d i v after) :
    Data.spreadObject d i v = some after := by
  obtain ⟨valid,r,trace,done,rfl⟩ := ran
  have allowed' : (guard (d.plain.contains i && d.copyable i v) : Option Unit) = some () := by
    rw [valid]; rfl
  rw [Data.spreadObject]
  refine repack allowed' ?_
  refine repack (Copy.copies_iff.mpr trace) ?_
  rw [done]; rfl
end JsProof.Test262.YieldSpread
