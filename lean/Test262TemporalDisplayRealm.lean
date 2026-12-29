import Test262TemporalDisplayView

/-!
The prototype carries every supported method and accessor at once.
Different getters have distinct callable identities. The plain return
objects have their own prototype addresses.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

inductive Member where
  | day | hour | minute | second | millisecond | microsecond | nanosecond
  | dateTime | time | text | json
  deriving DecidableEq, Lean.ToExpr

def Member.name : Member → String
  | .day => "day"
  | .hour => "hour"
  | .minute => "minute"
  | .second => "second"
  | .millisecond => "millisecond"
  | .microsecond => "microsecond"
  | .nanosecond => "nanosecond"
  | .dateTime => "toPlainDateTime"
  | .time => "toPlainTime"
  | .text => "toString"
  | .json => "toJSON"

def Member.getter : Member → Bool
  | .dateTime | .time | .text | .json => false
  | _ => true

def Member.admits (k : Member) : Source → Bool
  | .zoned .. => true
  | .instant _ => decide (k = .text ∨ k = .json)

def Member.slot (k : Member) (fn : ObjectId) : Descriptor :=
  if k.getter then .accessor (some fn) none false true else .data (.object fn) true false true

def members : List Member :=
  [.day,.hour,.minute,.second,.millisecond,.microsecond,.nanosecond,.dateTime,.time,.text,.json]

abbrev Methods := Member → ObjectId

structure Available (r : Realm) (ids : Methods) (x : Source) (w : World S) : Prop where
  first : TemporalBuiltin.ValueSlot w.heap r.root x.input.family.name r.ctor
  second : TemporalBuiltin.PrototypeSlot w.heap r.ctor (r.prototype x.input.family)
  members : ∀ k : Member, k.admits x = true →
    IntrinsicOwn.HasSlot w.heap (r.prototype x.input.family) (key k.name) (k.slot (ids k))
  callable : ∀ k : Member, k.admits x = true → r.calls (ids k) = true

section
variable {S : Type} {w z : World S} {x : Source} {ids : Methods} {r : Realm}

theorem Available.later (h : Available r ids x w) (ext : w.extendsHeap z) :
    Available r ids x z :=
  ⟨TemporalBrand.keeps ext h.first,TemporalBrand.keeps ext h.second,
   fun k allow => TemporalBrand.keeps ext (h.members k allow),h.callable⟩

end

namespace Example

def proto : Family → ObjectId
  | .dateTime => 5
  | .time => 6
  | _ => 4

def realm : Realm :=
  ⟨⟨0,1,2,3,proto,7,fun i => decide (i = 3 ∨ (7 ≤ i ∧ i < 18) ∨ i = 19)⟩,18,19⟩

def ids : Methods := fun k => 7 + k.ctorIdx

def holder (x : Source) := (members.filter (fun k => k.admits x)).foldr
  (fun k o => o.put (key k.name) (k.slot (ids k))) ({} : Object)

def world (x : Source) : World Unit :=
  ⟨⟨[TemporalBuiltin.Example.box x.input.family.name 3,{}, {},TemporalBuiltin.Example.owner 4,
    holder x,{},{}] ++ List.replicate 13 ({} : Object),()⟩,fun _ => none,0⟩

theorem owned (x : Source) (k : Member) (h : k.admits x = true) :
    (holder x).own (key k.name) = some (k.slot (ids k)) := by
  cases x <;> cases k <;> first | rfl | cases h

theorem live (x : Source) : Available realm ids x (world x) := by
  have addr : realm.prototype x.input.family = 4 := by cases x <;> rfl
  refine ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨TemporalBuiltin.Example.owner 4,rfl,?_⟩,?_,?_⟩
  · rw [addr]; rfl
  · intro k h
    rw [addr]
    exact ⟨holder x,rfl,owned _ _ h⟩
  · intro k _
    cases k <;> rfl

end Example

end JsProof.Test262.TemporalDisplay
