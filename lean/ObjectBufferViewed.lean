import ObjectDataView
import ObjectAccess

/-!
ECMA-262 (2025) §25.1.5.1. A brand test on the first argument does not
call getters, walk prototypes, or validate the current backing byte length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Viewed
open JsProof.Values

/-- Projections of the two families carrying [[ViewedArrayBuffer]]. -/
structure Slots where
  typed : TypedArrays.Slots := fun _ => none
  data : DataViews.Slots := fun _ => none

def isView (slots : Slots) (_this : Value) (args : List Value) : Bool :=
  let x := args.head?.getD .undef
  (TypedArrays.read slots.typed x).isSome || (DataViews.read slots.data x).isSome

inductive HasView (slots : Slots) : Value → Prop where
  | typed {i v} : slots.typed i = some v → HasView slots (.object i)
  | data {i v} : slots.data i = some v → HasView slots (.object i)

theorem isView_iff (slots : Slots) (receiver : Value) (args : List Value) :
    isView slots receiver args = true ↔ HasView slots (args.head?.getD .undef) := by
  unfold isView
  dsimp only
  rw [Bool.or_eq_true]
  constructor
  · rintro (typed | data)
    · cases ok : TypedArrays.read slots.typed (args.head?.getD .undef) with
      | none => rw [ok] at typed;cases typed
      | some pair =>
        obtain ⟨i,v⟩ := pair
        obtain ⟨arg,slot⟩ := TypedArrays.read_iff.mp ok
        rw [arg]
        exact .typed slot
    · cases ok : DataViews.read slots.data (args.head?.getD .undef) with
      | none => rw [ok] at data;cases data
      | some pair =>
        obtain ⟨i,v⟩ := pair
        obtain ⟨arg,slot⟩ := DataViews.read_iff.mp ok
        rw [arg]
        exact .data slot
  · intro yes
    generalize args.head?.getD .undef = x at *
    cases yes with
    | @typed i v slot =>
      exact .inl (by rw [TypedArrays.read_iff.mpr ⟨rfl,slot⟩]; rfl)
    | @data i v slot =>
      exact .inr (by rw [DataViews.read_iff.mpr ⟨rfl,slot⟩]; rfl)

theorem ignored_this (slots : Slots) (left right : Value) (args : List Value) :
    isView slots left args = isView slots right args := rfl

theorem ignored_rest (slots : Slots) (receiver arg : Value) (args : List Value) :
    isView slots receiver (arg :: args) = isView slots receiver [arg] := rfl

theorem absent (slots : Slots) (receiver : Value) :
    isView slots receiver [] = false := rfl

theorem no_slots {slots : Slots} {id} (a : slots.typed id = none)
    (b : slots.data id = none) (receiver : Value) :
    isView slots receiver [.object id] = false := by
  change (((slots.typed id).map (fun v => (id,v))).isSome ||
    ((slots.data id).map (fun v => (id,v))).isSome) = false
  rw [a,b];rfl

theorem primitive (slots : Slots) (receiver : Value) (x : Datum) :
    isView slots receiver [.primitive x] = false := rfl

theorem symbol (slots : Slots) (receiver : Value) (id : SymbolId) :
    isView slots receiver [.symbol id] = false := rfl

/-- Even an object with the exact same prototype as a real view, or a
proxy for it, gives false when its own internal slots are absent. -/
theorem independent_of_get {S : Type} (call : Calls S) (h : Heap S)
    (key : Key) (fuel : Nat) (out : Outcome S Value)
    {slots : Slots} {id} (a : slots.typed id = none) (b : slots.data id = none)
    (_read : get call h id key (.object id) fuel = some out) :
    isView slots (.object id) [.object id] = false := no_slots a b _

def viewBuffer (slots : Slots) (x : Value) : Completion Value :=
  match DataViews.read slots.data x with
  | some (_,v) => .normal (.object v.buffer)
  | none => .typeError

theorem data_getter {slots : Slots} {id slot} (yes : slots.data id = some slot) :
    viewBuffer slots (.object id) = .normal (.object slot.buffer) := by
  rw [viewBuffer,DataViews.read_iff.mpr ⟨rfl,yes⟩]

theorem data_view {slots : Slots} {id slot} (yes : slots.data id = some slot) (receiver) :
    isView slots receiver [.object id] = true :=
  (isView_iff ..).mpr (.data yes)

theorem typed_view {slots : Slots} {id slot} (yes : slots.typed id = some slot) (receiver) :
    isView slots receiver [.object id] = true :=
  (isView_iff ..).mpr (.typed yes)

end JsProof.Objects.Buffers.Viewed
