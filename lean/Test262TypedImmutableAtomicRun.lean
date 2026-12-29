import Test262TypedImmutableAtomicRead
import Test262TypedImmutableGate

/-!
The pinned helper selects only the immutable factory. The constructor visit is checked for every combination of optional Float16 and signed and unsigned BigInt arrays. The closed host enables all three, so each mutating call has twelve recipients and notify has two.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

open TypedImmutableGate (slots selected selection)
open TypedArrayFamily (visits_iff)

def enrolled (op : AtomicAccess.Op) (f16 i64 u64 : Bool) :=
  if op = .notify then [Element.int32] ++ (if i64 then [.bigInt64] else [])
  else Family.numeric.elements f16 ++ (if i64 then [.bigInt64] else []) ++
    (if u64 then [.bigUint64] else [])

theorem included (op : AtomicAccess.Op) (f16 i64 u64 : Bool) :
    Element.int32 ∈ enrolled op f16 i64 u64 := by
  unfold enrolled
  split <;> cases f16 <;> cases i64 <;> cases u64 <;> decide

theorem waitable (inside : e ∈ enrolled .notify f16 i64 u64) : Waitable e := by
  cases i64
  · have one : e = .int32 := List.mem_singleton.mp inside
    exact .inl one
  · change e ∈ [Element.int32,.bigInt64] at inside
    simpa only [Waitable,List.mem_cons,List.not_mem_nil,or_false] using inside

theorem roster (op : AtomicAccess.Op) :
    (enrolled op true true true).length = if op = .notify then 2 else 12 := by
  cases op <;> rfl

def writeClaim (p : Program) :=
  mode p.op = .write ∧ p.replacement.isSome = decide (p.op = .compareExchange) ∧
  p.amount = none ∧ p.calls = []

def notifyClaim (p : Program) :=
  p.op = .notify ∧ p.replacement = none ∧ p.amount = some 0 ∧ p.calls = [p.index,p.operand]

instance (p : Program) : Decidable (writeClaim p) := by unfold writeClaim; infer_instance
instance (p : Program) : Decidable (notifyClaim p) := by unfold notifyClaim; infer_instance

def verify (p : Program) := decide (writeClaim p ∨ notifyClaim p)

/-- Neither the index conversion nor any user continuation runs. The
caller may track the operand objects, log and backing storage in S. -/
def Stopped (op : AtomicAccess.Op) (e : Element) (w : World) :=
  ∀ {S A : Type} (request : Request S) (resume : Location → S → Except Fault A × S) (s : S),
    invoke op (slots e 8) w (.object 3) request resume s = (.error .typeError,s)

inductive Observed (p : Program) (e : Element) (w : World) : Prop where
  | denied : writeClaim p → Stopped p.op e w → Observed p e w
  | returned : notifyClaim p → Notified e w p.index p.operand → Observed p e w

structure Ran (p : Program) (e : Element) : Prop where
  allocation : 8 * e.bytes < 2^53 ∧ 8 * e.bytes ≤ 64
  view : Ready e 8 (setup e 8)
  observation : Observed p e (setup e 8)

theorem ran (ok : verify p = true) (inside : e ∈ enrolled p.op f16 i64 u64) :
    Ran p e := by
  have ready := prepared e 8
  refine ⟨byte_count e,ready,?_⟩
  rcases of_decide_eq_true ok with write|read
  · exact .denied write (fun _ _ _ => ready.denied write.1 _ _ _)
  · have acceptable : Waitable e := by
      rw [read.1] at inside
      exact waitable inside
    exact .returned read (notified ready acceptable _ _)

structure Passed (p : Program) : Prop where
  factories : ∀ f : Features, f.immutable = true → selected f = [.immutable]
  visited : ∀ f16 i64 u64, Visits (Ran p) (enrolled p.op f16 i64 u64)

theorem verified (ok : verify p = true) : Passed p :=
  ⟨fun _ enabled => selection enabled,fun _ _ _ => visits_iff.mpr (fun _ h => ran ok h)⟩

theorem verify_iff : verify p = true ↔ Passed p := by
  constructor
  · exact verified
  · intro ok
    have first := (visits_iff.mp (ok.visited true true true) .int32 (included ..)).observation
    apply decide_eq_true
    cases first with
    | denied claim _ => exact .inl claim
    | returned claim _ => exact .inr claim

end JsProof.Test262.TypedImmutableAtomic
