import Test262TypedArrayUpdate

/-! The descriptor visible at an explicit detach can be absent,
a fully specified object literal, or the result of a previous live
GetOwnProperty. A callback-triggered detach is a separate path.
It may also assign true to a local marker. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdateDetach
open Objects
open Objects.Properties (Fields)
open TypedArrayWrite (State Layout)
open TypedArrayUpdate (Image Mirrors)
open Values (Datum)

inductive Capture where
  | empty
  | literal (d : Fields)
  | live (key : Key)
  deriving Repr, Lean.ToExpr

def Capture.read (a : Image) : Capture → Option (Option Descriptor)
  | .empty => some none
  | .literal d =>
    if d.valid ∧ Fields.full d.complete = d then some (some d.complete) else none
  | .live key => do
    let n ← TypedArrayUpdate.numeric key
    return some (← a.own n)

inductive Captured (c : Layout) (s : State Bool) : Capture → Option Descriptor → Prop where
  | empty : Captured c s .empty none
  | literal {d : Fields} : d.valid = true → Fields.full d.complete = d →
      Captured c s (.literal d) (some d.complete)
  | live : TypedArrayIndex.Own (c.snapshot s) s.heap key (some d) →
      Captured c s (.live key) (some d)

theorem captured {a : Image} {c : Layout} {s : State Bool} {src : Capture}
    (ok : Mirrors a c s) (read : src.read a = some saved) : Captured c s src saved := by
  cases src with
  | empty => cases read;exact .empty
  | literal d =>
    rw [Capture.read] at read
    split at read
    · rename_i full;cases read;exact .literal full.1 full.2
    · cases read
  | live key =>
    obtain ⟨n,route,tail⟩ := Assign.bind_some_iff.mp read
    obtain ⟨d,found,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    have own := TypedArrayIndex.Own.numeric (a := c.snapshot s) (h := s.heap)
      (TypedArrayUpdate.numeric_iff.mp route)
    rw [← ok.own,found] at own
    exact .live own

inductive Trigger where
  | explicit (capture : Capture)
  | conversion (definition : Bool) (key : Key) (v : Datum) (mark expected : Bool)
  deriving Repr, Lean.ToExpr

def Trigger.writes : Trigger → Bool
  | .explicit _ => false
  | .conversion _ _ _ mark _ => mark

def off (s : State Bool) (mark : Bool) : State Bool :=
  {s with
    capacity := .detached
    heap := if mark then {s.heap with extra := true} else s.heap}

theorem off_frame (s : State Bool) (mark : Bool) :
    (off s mark).capacity = .detached ∧ (off s mark).bytes = s.bytes ∧
    (off s mark).heap.nodes = s.heap.nodes ∧
    (off s mark).heap.extra = (mark || s.heap.extra) := by
  cases mark <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem matching {a : Image} {c : Layout} {s : State Bool} (ok : Mirrors a c s) (mark : Bool) :
    Mirrors a.detach c (off s mark) := ⟨ok.family,ok.agrees,rfl,(fun _ bad => by cases bad)⟩

def hook (v : Datum) (mark : Bool) : TypedArrayWrite.Primitive Bool := fun id s =>
  if id = 2 then some (.normal v,off s mark) else none

def Trigger.prepare (a : Image) : Trigger → Option (Option Descriptor)
  | .explicit src => src.read a
  | .conversion definition key v _ expected => do
    let n ← TypedArrayUpdate.numeric key
    let .normal _ ← TypedArrayWrite.scalar a.big v | none
    if expected ∧ (definition = true → (a.index n).isSome = true) then return none else none

end JsProof.Test262.TypedArrayUpdateDetach
