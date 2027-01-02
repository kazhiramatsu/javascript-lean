import ObjectTypedRangePrepare
import FlowTypedPrimitive

/-! Shared operations for TypedArray.prototype.copyWithin and fill.
Validation is a read against the live heap. Coercions may change it.
An undefined end skips conversion and uses the entry length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedRanges
open Objects (Heap Outcome)
open Objects.TypedArrays
open Objects.TypedArrays.Ranges (Ops Request Commit)
open Objects.ArrayRange (Copy)
open Objects.ArrayEdit (relative)
open Objects.ArraySearch (truncate)
open Linear (Code effect sequence continue_eq)
open Values (Number Datum)
open Test262.TypedPrimitiveComposition (after after_effect)

abbrev Command := Ranges.Plan
abbrev Action (S A : Type) := Code (Heap S) (Objects.Completion A)

structure Port (S : Type) where
  check : Code (Heap S) (Option Nat)
  number : Objects.Value → Action S Number
  scalar : Objects.Value → Action S Datum

structure Models {S : Type} (port : Port S) (ops : Ops S) : Prop where
  check : ∀ h, effect port.check h = some (ops.check h,h)
  number : ∀ v h, effect (port.number v) h = ops.number h v
  scalar : ∀ v h, effect (port.scalar v) h = ops.scalar h v

variable {S : Type} {port : Port S} {ops : Ops S} {h : Heap S}

def validate (port : Port S) (finish : Nat → Action S Command) : Action S Command :=
  port.check.bind fun
    | none => .done .typeError
    | some n => finish n

theorem validate_effect (m : Models port ops) (finish : Nat → Action S Command) (h : Heap S) :
    effect (validate port finish) h =
      match ops.check h with
      | none => some (.typeError,h)
      | some n => effect (finish n) h := by
  rw [validate,sequence,m.check]
  cases ops.check h <;> rfl

def checked (port : Port S) (f : Nat → Command) : Action S Command :=
  validate port fun len => .done (.normal (f len))

theorem checked_effect (m : Models port ops) (f : Nat → Command) (h : Heap S) :
    effect (checked port f) h = Ranges.checked ops h f := by
  rw [checked,validate_effect m,Ranges.checked]
  cases ops.check h <;> rfl

def revisit (port : Port S) (n d s e : Nat) : Action S Command :=
  let c := Copy.make n d s e
  if c.count = 0 then .done (.normal (.copyWithin c n))
  else checked port (.copyWithin c)

theorem revisit_effect (m : Models port ops) (n d s e : Nat) (h : Heap S) :
    effect (revisit port n d s e) h = Ranges.revisit ops n d s e h := by
  unfold revisit Ranges.revisit
  dsimp only
  split
  · rfl
  · exact checked_effect m _ h

def index (n : Nat) (x : Number) := relative n (truncate x)

def readEnd (port : Port S) (n : Nat) (v : Objects.Value) : Action S Nat :=
  (port.number v).bind fun out => .done (out.map (index n))

theorem readEnd_effect (m : Models port ops) (n : Nat) (v : Objects.Value) (h : Heap S) :
    effect (readEnd port n v) h = (ops.number h v).map (Outcome.map (index n)) := by
  rw [readEnd,sequence,m.number]
  cases ops.number h v with
  | none => rfl
  | some pair => cases pair; rfl

def endAt (port : Port S) (n : Nat) : Objects.Value → Action S Nat
  | .primitive .undef => .done (.normal n)
  | v => readEnd port n v

theorem endAt_effect (m : Models port ops) (n : Nat) (v : Objects.Value) (h : Heap S) :
    effect (endAt port n v) h = Ranges.endAt ops n h v := by
  cases v with
  | primitive d => cases d <;> first | rfl | exact readEnd_effect m n _ h
  | _ => exact readEnd_effect m n _ h

end JsProof.Flow.TypedRanges
