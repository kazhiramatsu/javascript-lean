import ObjectTypedArray
import ObjectImmutableBuffer

/-!
TC39 Immutable ArrayBuffers proposal, §§23.2.3.6, 9, 25, 26, 29
and 23.2.4.4. This is a separate extension of the ES2025 model.
https://tc39.es/proposal-immutable-arraybuffer/#sec-validatetypedarray

set checks the receiver slot and immutability before evaluating
ToIntegerOrInfinity(offset). Its bounds check still belongs to the
later transfer phase. sort checks a supplied comparison function before
validating its receiver. Other mutators validate with write access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Immutable

abbrev Protection := ObjectId → Bool

inductive Access where
  | read | write
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Method where
  | copyWithin | fill | reverse | set
  | sort (allowed : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Reason where
  | comparator | brand | immutable | bounds
  deriving DecidableEq, Repr

inductive Result where
  | denied (reason : Reason)
  | valid (record : Witness)
  | offset (id : ObjectId) (view : View)
  deriving DecidableEq, Repr

def check (slots : Slots) (load : Observe) (locked : Protection) (access : Access)
    (value : Value) : Result :=
  match TypedArrays.read slots value with
  | none => .denied .brand
  | some (id,view) =>
    if access = .write ∧ locked view.buffer = true then .denied .immutable
    else
      let w := witness load id view
      if w.outOfBounds then .denied .bounds else .valid w

def Result.completion : Result → Option (Completion Witness)
  | .denied _ => some .typeError
  | .valid w => some (.normal w)
  | .offset .. => none

def enter (slots : Slots) (load : Observe) (locked : Protection) (method : Method)
    (value : Value) : Result :=
  match method with
  | .sort false => .denied .comparator
  | .set =>
    match TypedArrays.read slots value with
    | none => .denied .brand
    | some (id,view) => if locked view.buffer then .denied .immutable else .offset id view
  | _ => check slots load locked .write value

variable {slots : Slots} {load : Observe} {locked : Protection} {x : Value}
  {i : ObjectId} {v : View} {op : Method}

theorem read_agrees (slots : Slots) (load : Observe) (locked : Protection) (x : Value) :
    (check slots load locked .read x).completion = some (validate slots load x) := by
  unfold check validate
  cases slot : TypedArrays.read slots x with
  | none => rfl
  | some pair =>
    obtain ⟨i,v⟩ := pair
    dsimp only
    rw [ite_eq_right (show ¬(Access.read = .write ∧ locked v.buffer = true) from
      fun h => by cases h.1)]
    cases (witness load i v).outOfBounds <;> rfl

theorem write_agrees (slot : TypedArrays.read slots x = some (i,v))
    (yes : locked v.buffer = false) (load : Observe) :
    (check slots load locked .write x).completion = some (validate slots load x) := by
  rw [← read_agrees slots load locked x,check,check,slot]
  dsimp only
  rw [yes];rfl

theorem write_locked (slot : TypedArrays.read slots x = some (i,v))
    (yes : locked v.buffer = true) (load : Observe) :
    check slots load locked .write x = .denied .immutable := by
  rw [check,slot]
  dsimp only
  rw [ite_eq_left ⟨rfl,yes⟩]

theorem blocked (slot : TypedArrays.read slots x = some (i,v))
    (yes : locked v.buffer = true) (allow : op ≠ .sort false) (load : Observe) :
    enter slots load locked op x = .denied .immutable := by
  cases op with
  | set => rw [enter,slot];dsimp only;rw [yes];rfl
  | sort ok =>
    cases ok with
    | false => exact False.elim (allow rfl)
    | true => exact write_locked slot yes load
  | _ => exact write_locked slot yes load

theorem mutable_set (slot : TypedArrays.read slots x = some (i,v))
    (yes : locked v.buffer = false) (load : Observe) :
    enter slots load locked .set x = .offset i v := by
  rw [enter,slot];dsimp only;rw [yes];rfl

def perform {S A : Type} (result : Result) (h : Heap S)
    (body : Witness → Heap S → Option (Outcome S A))
    (offset : ObjectId → View → Heap S → Option (Outcome S A)) :
    Option (Outcome S A) :=
  match result with
  | .denied _ => some (.typeError,h)
  | .valid w => body w h
  | .offset i v => offset i v h

theorem no_effect {S A : Type} (slot : TypedArrays.read slots x = some (i,v))
    (yes : locked v.buffer = true) (allow : op ≠ .sort false) (load : Observe)
    (h : Heap S) (body : Witness → Heap S → Option (Outcome S A)) (offset) :
    perform (enter slots load locked op x) h body offset = some (.typeError,h) := by
  rw [blocked slot yes allow];rfl

end JsProof.Objects.TypedArrays.Immutable
