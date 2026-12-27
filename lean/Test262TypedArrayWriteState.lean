import Test262TypedArrayIndex

/-! ECMA-262 (2025) §§7.1.4, 7.1.13, 10.4.5.18. The immutable view
layout is separate from the effectful conversion state. A host-supplied
object-to-primitive step can change the backing block, capacity and
ordinary heap or throw. The scalar conversion then observes that state.
Strings to BigInt remain outside this conversion fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects TypedArrays DataViews
open TypedArrayIndex (Snapshot)
open Values (Datum Number)

structure Layout where
  id : ObjectId
  view : View
  little : Bool

structure State (S : Type) where
  capacity : Capacity
  bytes : Bytes
  heap : Heap S

abbrev Outcome (S A : Type) := Objects.Completion A × State S
abbrev Primitive (S : Type) := ObjectId → State S → Option (Outcome S Datum)

variable {S : Type}

def Layout.record (c : Layout) (s : State S) : Witness := ⟨c.id,c.view,s.capacity⟩

def Layout.snapshot (c : Layout) (s : State S) : Snapshot := ⟨c.record s,c.little,s.bytes⟩

def fromView (a : Snapshot) := Layout.mk a.record.id a.record.view a.little

def fromHeap (a : Snapshot) (h : Heap S) : State S :=
  ⟨a.record.capacity,a.bytes,h⟩

theorem open_snapshot (a : Snapshot) (h : Heap S) :
    (fromView a).snapshot (fromHeap a h) = a := rfl

def isBig : Element → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

def scalar (big : Bool) : Datum → Option (Objects.Completion Datum)
  | .big z => some (if big then .normal (.big z) else .typeError)
  | .number n => some (if big then .typeError else .normal (.number n))
  | .undef => some (if big then .typeError else .normal (.number .nan))
  | .null => some (if big then .typeError else .normal (.number .posZero))
  | .flag b => some (.normal (if big then .big (if b then 1 else 0)
      else .number (.ofNat (if b then 1 else 0))))
  | .text units => if big then none else do return .normal (.number (← NumericText.toNumber units))

def raw (hook : Primitive S) (s : State S) : Objects.Value → Option (Outcome S Datum)
  | .primitive v => some (.normal v,s)
  | .symbol _ => some (.typeError,s)
  | .object id => hook id s

def convert (hook : Primitive S) (c : Layout) (s : State S) (v : Objects.Value) :
    Option (Outcome S Datum) := do
  let (result,t) ← raw hook s v
  match result with
  | .normal d => return (← scalar (isBig c.view.element) d,t)
  | .typeError => return (.typeError,t)
  | .throwValue x => return (.throwValue x,t)

inductive Converted (hook : Primitive S) (c : Layout) (s : State S) (v : Objects.Value) :
    Outcome S Datum → Prop where
  | scalar : raw hook s v = some (.normal d,t) →
      scalar (isBig c.view.element) d = some r → Converted hook c s v (r,t)
  | typeError : raw hook s v = some (.typeError,t) → Converted hook c s v (.typeError,t)
  | thrown : raw hook s v = some (.throwValue x,t) → Converted hook c s v (.throwValue x,t)

variable {hook : Primitive S} {c : Layout} {s : State S} {v : Objects.Value}

theorem convert_iff : convert hook c s v = some out ↔ Converted hook c s v out := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,step,done⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal d =>
      obtain ⟨_,eq,final⟩ := Assign.bind_some_iff.mp done
      cases final
      exact .scalar step eq
    | typeError => cases done;exact .typeError step
    | throwValue => cases done;exact .thrown step
  · intro trace
    cases trace with
    | typeError failed => rw [convert,failed];rfl
    | thrown thrown => rw [convert,thrown];rfl
    | scalar step done =>
      rw [convert,step]
      change (scalar _ _).bind _ = _
      rw [done];rfl

theorem Converted.retain (step : Converted hook c s (.primitive value) (r,t)) :
    TypedArrayWrite.scalar (isBig c.view.element) value = some r ∧ t = s := by
  cases step with
  | scalar direct result => cases direct;exact ⟨result,rfl⟩
  | typeError failed => cases failed
  | thrown failed => cases failed

end JsProof.Test262.TypedArrayWrite
