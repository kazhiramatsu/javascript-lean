import Test262RegExpMatchSlotsVerify
import Test262RegExpIndexViewQuery

/-! Observations share one match array, its indices array and one
threaded heap. In particular a deleted index cannot be probed again. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (child Child accessed range checkArray ComparedTo compared)
open RegExpIndexView (lengths EqualLengths equal_lengths)

inductive Action where
  | size
  | pair (row start stop : Nat)
  | slice (row : Nat)
  | flags (k : Text) (f : RegExpResultProbe.Flags)
  deriving Lean.ToExpr

structure Program where
  input : Input
  actions : List Action
  deriving Lean.ToExpr

def step (x : Input) (s : Slots) (h : World) : Action → Option World
  | .size => if lengths h s.pairs s.result then some h else none
  | .pair n a b => do
    let i ← child h s.pairs (Assign.indexKey n)
    checkArray h i (range a b)
  | .slice n => sliced x s n h
  | .flags k f => probe h s.pairs k f

inductive Step (x : Input) (s : Slots) (h : World) : Action → World → Prop where
  | size : EqualLengths h s.pairs s.result → Step x s h .size h
  | pair : Child h s.pairs (Assign.indexKey n) i → ComparedTo h i (range a b) t →
      Step x s h (.pair n a b) t
  | slice : Sliced x s n h t → Step x s h (.slice n) t
  | flags : Probed h s.pairs k f t → Step x s h (.flags k f) t

theorem stepped (ok : step x s h a = some t) : Step x s h a t := by
  cases a with
  | size =>
    rw [step] at ok
    split at ok
    next yes => cases ok;exact .size (equal_lengths yes)
    next => cases ok
  | pair =>
    obtain ⟨i,found,done⟩ := Assign.bind_some_iff.mp ok
    exact .pair (accessed found) (compared done)
  | slice => exact .slice (slice_equal ok)
  | flags => exact .flags (probed ok)

def run (x : Input) (s : Slots) : World → List Action → Option World
  | h,[] => some h
  | h,a::as => (step x s h a).bind fun u => run x s u as

inductive Ran (x : Input) (s : Slots) : World → List Action → World → Prop where
  | nil : Ran x s h [] h
  | cons : Step x s h a u → Ran x s u as t → Ran x s h (a::as) t

theorem ran (ok : run x s h actions = some t) : Ran x s h actions t := by
  induction actions generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := ((setup p.input).bind fun (s,h) => run p.input s h p.actions).isSome

def Verified (p : Program) :=
  ∃ s h t, Prepared p.input s h ∧ Ran p.input s h p.actions t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ready : setup p.input with
  | none => rw [ready] at ok;cases ok
  | some v =>
    obtain ⟨s,h⟩ := v
    rw [ready] at ok
    change (run p.input s h p.actions).isSome = true at ok
    cases done : run p.input s h p.actions with
    | none => rw [done] at ok;cases ok
    | some t => exact ⟨s,h,t,prepared ready,ran done⟩


end JsProof.Test262.RegExpMatchSlots
