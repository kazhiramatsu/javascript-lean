import ObjectArrayDescriptor
import ObjectRegExpSplitLimit
import ObjectStringConversion
import ObjectOutcomeTrace

/-!
ArraySetLength per ECMA-262 (2025) §10.4.2.4. Without a value
there is no conversion. Otherwise ToUint32 and ToNumber convert
the same input independently. The first pass normalizes to an
unsigned integer. The second can observe the first pass's effects.
The current length is retrieved only after both conversions and the
range check. RangeError belongs to the current execution realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.SetLength
open Values

open Assign (lengthKey)
open Properties (Fields)
open Outcome (after Follows)
open RegExpSplit (uint)

variable {S : Type}

abbrev Code (S : Type) := Strings.Ops S

def range (proto : ObjectId) (h : Heap S) : Outcome S Bool :=
  let (i,t) := h.allocate {prototype:=some proto}
  (.throwValue (.object i),t)

def store (h : Heap S) (i : ObjectId) (r : Bool × Object) : Outcome S Bool :=
  (.normal r.1,h.setNode i r.2)

def compare (first second : Number) := (Number.ofNat (uint first)).sameValueZero second

def commit (proto i : ObjectId) (d : Fields) (first second : Number) (h : Heap S) :
    Option (Outcome S Bool) := do
  if compare first second then
    let o ← h.node i
    let (n,w) ← lengthOf o
    return store h i (changeSize o n w d (uint first))
  else return range proto h

def apply (ops : Code S) (proto i : ObjectId) (d : Fields) (h : Heap S) :
    Option (Outcome S Bool) :=
  match d.value with
  | none => (h.node i).map fun o => store h i (ordinary o d)
  | some v =>
    after (Strings.toNumber ops h v) fun first t =>
    after (Strings.toNumber ops t v) fun second => commit proto i d first second

def Converted (ops : Code S) (v : Value) (h : Heap S) :=
  Strings.Coerced ops h v .number ops.codec.asNumber

inductive Commits (proto i : ObjectId) (d : Fields) (first second : Number) (h : Heap S) :
    Outcome S Bool → Prop where
  | rangeError : compare first second = false → Commits proto i d first second h (range proto h)
  | resized : compare first second = true → h.node i = some o → lengthOf o = some (n,w) →
      Commits proto i d first second h (store h i (changeSize o n w d (uint first)))

def Applied (ops : Code S) (proto i : ObjectId) (d : Fields) (h : Heap S)
    (out : Outcome S Bool) : Prop :=
  match d.value with
  | none => ∃ o, h.node i = some o ∧ store h i (ordinary o d) = out
  | some v => Follows (Converted ops v h) (fun first t =>
      Follows (Converted ops v t) (Commits proto i d first)) out

variable {ops : Code S} {proto i : ObjectId} {d : Fields} {first second : Number}
  {h : Heap S} {out : Outcome S Bool}

theorem commit_iff : commit proto i d first second h = some out ↔
    Commits proto i d first second h out := by
  constructor
  · intro ok
    unfold commit at ok
    split at ok
    next same =>
      obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨n,w⟩,read,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .resized same hit read
    next bad =>
      cases ok
      exact .rangeError (Bool.eq_false_iff.mpr bad)
  · intro witness
    cases witness with
    | rangeError bad => rw [commit,bad];rfl
    | resized same node size =>
      rw [commit,same,ite_eq_left rfl]
      exact Assign.bind_some_iff.mpr ⟨_,node,Assign.bind_some_iff.mpr ⟨_,size,rfl⟩⟩

theorem applied_iff : apply ops proto i d h = some out ↔ Applied ops proto i d h out := by
  unfold apply Applied
  cases d.value with
  | none => exact ⟨Assign.map_some,fun ⟨_,found,eq⟩ => by rw [found];exact congrArg some eq⟩
  | some v =>
      exact Outcome.after_iff (fun _ => Strings.coerce_iff)
        (fun _ _ => Outcome.after_iff (fun _ => Strings.coerce_iff) (fun _ _ => commit_iff))

theorem Applied.unique {other} (left : Applied ops proto i d h out)
    (right : Applied ops proto i d h other) : out = other :=
  Option.some.inj ((applied_iff.mpr left).symm.trans (applied_iff.mpr right))

theorem current_realm (proto : ObjectId) (h : Heap S) :
    ∃ e t, range proto h = (.throwValue (.object e),t) ∧ h.node e = none ∧
      t.node e = some {prototype:=some proto} ∧ t.extra = h.extra ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  refine ⟨_,_,rfl,h.allocate_fresh {prototype:=some proto},
    h.node_allocate {prototype:=some proto},rfl,?_⟩
  intro j o before
  exact Heap.allocate_preserves before _

end JsProof.Objects.Arrays.SetLength
