import ObjectIntlDurationRowReads
import ObjectIdentityCompare
import NumberPrecision

/-!
The source either reads both array elements directly or resumes zip for a fresh triple and destructures it in order. In the former case test HasProperty before reading units, in the latter guard the unit read by ToBoolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Rows
open ArrayJoin (item)
open Assign (lengthKey indexKey)
open ListParts (packed)
open Values (Number)

def pos (i : Nat) : Value := .primitive (.number (.ofNat i))

def Triple (i x y : Nat) : Prop :=
  let values := [pos i,Value.object x,Value.object y]
  let array := packed 1 values
  Arrays.literal (some 1) (values.map some) = some array ∧
    array.own lengthKey = some (Arrays.lengthDesc 3 true) ∧
    array.own (indexKey 0) = some (.fresh (pos i)) ∧
    array.own (indexKey 1) = some (.fresh (.object x)) ∧
    array.own (indexKey 2) = some (.fresh (.object y))

theorem triple (i x y) : Triple i x y := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def condition (zip : Bool) (p : DisplayPart) : Bool :=
  if zip then p.unit.any Values.Text.truth else p.unit.isSome

def row (zip : Bool) (p : DisplayPart) : List Value :=
  [.primitive (.text p.kind),.primitive (.text p.value)] ++
  (if zip then [] else [.primitive (.flag p.unit.isSome)]) ++
  (if condition zip p then [(unitEntry p).getD .undef] else [])

theorem selected (zip p) (yes : condition zip p = true) :
    ∃ t, p.unit = some t ∧ (unitEntry p).getD .undef = .primitive (.text t) := by
  unfold condition at yes
  cases h : p.unit with
  | none => rw [h] at yes;cases zip <;> cases yes
  | some t => exact ⟨_,rfl,by rw [unitEntry,h];rfl⟩

inductive Walk {S : Type} (zip : Bool) (h : Heap S) (a b : ObjectId) (size : Nat) :
    Nat → Bucket → List Value → Prop where
  | endOfArray : Walk zip h a b size size [] []
  | step : i < size →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Entry h a x i p → Entry h b y i p → x ≠ y →
      (zip = true → Triple i x y) →
      (condition zip p = true → ∃ s, p.unit = some s ∧
        (unitEntry p).getD .undef = .primitive (.text s)) →
      Walk zip h a b size (i+1) ps checks →
      Walk zip h a b size i (p::ps) (row zip p ++ checks)

variable {S : Type} {h u : Heap S} {a b : ObjectId} {ps : Bucket}

theorem walk (zip : Bool) (small : ps.length ≤ Arrays.maxLength) (done : Both h u a b ps) :
    Walk zip u a b ps.length 0 ps (ps.flatMap (row zip)) := by
  have aux (tail : Bucket) (i : Nat) (size : i + tail.length = ps.length)
      (items : ∀ k p, item tail k = some p → item ps (i+k) = some p) :
      Walk zip u a b ps.length i tail (tail.flatMap (row zip)) := by
    induction tail generalizing i with
    | nil =>
      change i = ps.length at size
      rw [size];exact .endOfArray
    | cons p tail ih =>
      rw [List.length_cons,Nat.add_succ] at size
      have step : i < ps.length := by rw [← size];exact Nat.lt_succ_of_le (Nat.le_add_right ..)
      have le : i+1 ≤ 2^53 := Nat.le_trans step (Nat.le_trans small (by decide))
      obtain ⟨x,y,different,left,right⟩ := done.pair i p (items 0 p rfl)
      rw [List.flatMap_cons]
      refine .step step (Number.natural_exact le) left right different (fun _ => triple ..)
        (selected zip p) (ih (i+1) ?_ ?_)
      · rw [Nat.succ_add,size]
      · intro k q hit
        rw [Nat.succ_add,← Nat.add_succ]
        exact items (k+1) q hit
  exact aux ps 0 (Nat.zero_add _) (fun k _ hit => by rw [Nat.zero_add]; exact hit)

def checks (zip : Bool) (ps : Bucket) :=
  [Value.primitive (.flag true),.primitive (.flag true),pos ps.length] ++ ps.flatMap (row zip)

inductive SameSchedule : List Value → List Value → Prop where
  | complete : SameSchedule [] []
  | next : Identity.same x y = true → SameSchedule xs ys → SameSchedule (x::xs) (y::ys)

theorem agreement {xs ys} (eq : xs = ys) : SameSchedule xs ys := by
  cases eq
  induction xs with
  | nil => exact .complete
  | cons _ _ ih => exact .next ((Identity.same_iff ..).mpr rfl) ih

structure Compared (zip : Bool) (h : Heap S) (ps expected : Bucket) : Prop where
  equal : ps = expected
  execution : ∃ u a b, Both h u a b ps ∧ Walk zip u a b ps.length 0 ps (ps.flatMap (row zip))
  initial : 3 ≤ (checks zip ps).length
  passed : SameSchedule (checks zip ps) (checks zip expected)

theorem compared (zip : Bool) {expected} (eq : ps = expected) (h0 : h.node 0 = some {}) (small : ps.length ≤ Arrays.maxLength) :
    Compared zip h ps expected := by
  obtain ⟨u,a,b,done⟩ := both h0 small
  refine ⟨eq,⟨u,a,b,done,walk zip small done⟩,?_,agreement (congrArg (checks zip) eq)⟩
  rw [checks,List.length_append]
  exact Nat.le_add_right ..

end Rows

end JsProof.Objects.Intl.Duration.Render
