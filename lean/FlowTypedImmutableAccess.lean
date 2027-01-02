import FlowLinear
import ObjectTypedImmutable

/-! Immutable ArrayBuffers extension. Resolve the receiver first.
Ordinary validation checks the protection bit before any length
observation. The set entry delegates offset conversion before length
validation, and sort can stop at a non-callable comparator. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedLocks
open Objects.TypedArrays (Slots Observe Witness View witness read)
open Objects.TypedArrays.Immutable (Access Protection Method)
open Linear (Code effect trace_iff expansion)
abbrev Response := Objects.TypedArrays.Immutable.Result

structure Realm (S : Type) where
  slots : S → Slots
  load : S → Observe
  locked : S → Protection

variable {S : Type} {m : Realm S} {s t : S} {x : Objects.Value}
  {op : Method} {access : Access} {r : Response}

def inspect (m : Realm S) (access : Access) (x : Objects.Value) : Code S Response :=
  .read fun s => match read (m.slots s) x with
  | none => .done (.denied .brand)
  | some (id,v) => .read fun t =>
    if access = .write ∧ m.locked t v.buffer = true then .done (.denied .immutable)
    else .read fun h =>
      let w := witness (m.load h) id v
      if w.outOfBounds then .done (.denied .bounds) else .done (.valid w)

theorem inspect_effect (m : Realm S) (access : Access) (x : Objects.Value) (s : S) :
    effect (inspect m access x) s =
      some (Objects.TypedArrays.Immutable.check (m.slots s) (m.load s) (m.locked s) access x,s) := by
  rw [inspect,effect,Objects.TypedArrays.Immutable.check]
  cases read (m.slots s) x with
  | none => rfl
  | some pair =>
    obtain ⟨id,v⟩ := pair
    dsimp only
    rw [effect]
    by_cases bad : access = .write ∧ m.locked s v.buffer = true
    · rw [ite_eq_left bad,ite_eq_left bad];rfl
    · rw [ite_eq_right bad,ite_eq_right bad,effect]
      cases (witness (m.load s) id v).outOfBounds <;> rfl

theorem inspect_iff : VM.Trace expansion (VM.start (inspect m access x) s)
    (VM.start (.done r) t) ↔
    Objects.TypedArrays.Immutable.check (m.slots s) (m.load s) (m.locked s) access x = r ∧ s = t := by
  rw [trace_iff,inspect_effect,Option.some.injEq,Prod.mk.injEq]

def enter (m : Realm S) (op : Method) (x : Objects.Value) : Code S Response :=
  match op with
  | .sort false => .done (.denied .comparator)
  | .set => .read fun s => match read (m.slots s) x with
    | none => .done (.denied .brand)
    | some (id,v) => .read fun t =>
      if m.locked t v.buffer then .done (.denied .immutable) else .done (.offset id v)
  | _ => inspect m .write x

theorem enter_effect (m : Realm S) (op : Method) (x : Objects.Value) (s : S) :
    effect (enter m op x) s =
      some (Objects.TypedArrays.Immutable.enter (m.slots s) (m.load s) (m.locked s) op x,s) := by
  cases op with
  | set =>
    rw [enter,effect,Objects.TypedArrays.Immutable.enter]
    cases read (m.slots s) x with
    | none => rfl
    | some pair =>
      obtain ⟨id,v⟩ := pair
      dsimp only
      rw [effect]
      cases m.locked s v.buffer <;> rfl
  | sort valid =>
    cases valid
    · rfl
    · exact inspect_effect _ _ _ _
  | copyWithin | fill | reverse => exact inspect_effect _ _ _ _

theorem enter_iff : VM.Trace expansion (VM.start (enter m op x) s)
    (VM.start (.done r) t) ↔
    Objects.TypedArrays.Immutable.enter (m.slots s) (m.load s) (m.locked s) op x = r ∧ s = t := by
  rw [trace_iff,enter_effect,Option.some.injEq,Prod.mk.injEq]

end JsProof.Flow.TypedLocks
