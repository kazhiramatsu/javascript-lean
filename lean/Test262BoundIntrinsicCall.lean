import Test262Descriptor
import Test262ObjectBoxValues
import ObjectBoundProperties
import Test262NumericText

/-! Call projections for six pristine global constructors invoked without new.
Date() is abstracted over the entire set of possible result strings.
The object branch uses the same Boolean, Number and String internal
slots as ObjectBox. Array creation uses the single-number length rule. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open Objects
open ObjectBox (World Brand)
open DescriptorScripts (V Scalar)
open Values (Datum Text Number)

inductive Builtin where
  | number | string | boolean | object | array | date
  deriving Repr, Lean.ToExpr, DecidableEq

def Builtin.spelling : Builtin → String
  | .number => "Number"
  | .string => "String"
  | .boolean => "Boolean"
  | .object => "Object"
  | .array => "Array"
  | .date => "Date"

def Builtin.target : Builtin → ObjectId
  | .number => Brand.number.ctor
  | .string => Brand.string.ctor
  | .boolean => Brand.boolean.ctor
  | .object => Brand.ordinary.ctor
  | .array => Brand.array.ctor
  | .date => ObjectBox.initial.nodes.length

def Builtin.arity : Builtin → Nat
  | .date => 7
  | _ => 1

def first (vs : List V) := vs.head?.getD Objects.Value.undef

def numberOf : List V → Option Number
  | [] => some .posZero
  | .primitive (.number n) :: _ => some n
  | .primitive (.flag b) :: _ => some (.ofNat (if b then 1 else 0))
  | .primitive (.text s) :: _ => NumericText.toNumber s
  | .primitive .null :: _ => some .posZero
  | .primitive .undef :: _ => some .nan
  | _ => none

def stringOf : List V → Option Text
  | [] => some []
  | x::_ => ObjectBox.text x

def allocate (h : World) (o : Object) : V × World :=
  let (i,t) := h.allocate o
  (.object i,{t with extra := {t.extra with arrays := i :: t.extra.arrays}})

def intrinsic (clock : Text) (h : World) (args : List V) : Builtin → Option (V × World)
  | .number => do return (.primitive (.number (← numberOf args)),h)
  | .string => do return (.primitive (.text (← stringOf args)),h)
  | .boolean => some (.primitive (.flag (ObjectBox.truth (first args))),h)
  | .object => ObjectBox.applyObject h .call (first args)
  | .array => do return allocate h (← Arrays.construct (some Brand.array.prototype) args)
  | .date => some (.primitive (.text clock),h)

def Invoked (clock : Text) (h : World) (args : List V) (builtin : Builtin) (v : V)
    (t : World) : Prop :=
  match builtin with
  | .number => ∃ n, numberOf args = some n ∧ v = .primitive (.number n) ∧ t = h
  | .string => ∃ s, stringOf args = some s ∧ v = .primitive (.text s) ∧ t = h
  | .boolean => v = .primitive (.flag (ObjectBox.truth (first args))) ∧ t = h
  | .object => ObjectBox.applyObject h .call (first args) = some (v,t)
  | .array => ∃ o, Arrays.Constructs (some Brand.array.prototype) args (some o) ∧
      allocate h o = (v,t)
  | .date => v = .primitive (.text clock) ∧ t = h

theorem intrinsic_iff {clock : Text} {h t : World} {args : List V} {b : Builtin} {v : V} :
    intrinsic clock h args b = some (v,t) ↔ Invoked clock h args b v t := by
  cases b <;> rw [intrinsic,Invoked]
  · constructor
    · intro ok
      obtain ⟨n,converted,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨n,converted,rfl,rfl⟩
    · rintro ⟨n,converted,rfl,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨n,converted,rfl⟩
  · constructor
    · intro ok
      obtain ⟨s,converted,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨s,converted,rfl,rfl⟩
    · rintro ⟨s,converted,rfl,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨s,converted,rfl⟩
  · constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  · constructor
    · intro ok
      obtain ⟨o,made,eq⟩ := Assign.bind_some_iff.mp ok
      exact ⟨o,Arrays.construct_iff.mp made,Option.some.inj eq⟩
    · rintro ⟨o,made,eq⟩
      exact Assign.bind_some_iff.mpr ⟨o,Arrays.construct_iff.mpr made,congrArg some eq⟩
  · constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl

end JsProof.Test262.BoundIntrinsic
