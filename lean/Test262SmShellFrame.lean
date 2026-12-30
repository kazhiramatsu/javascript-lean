import Test262SmDelegateParse

/-!
A direct call looks up next on the receiver. A suspended yield* caches the method, which can itself be a wrapper reading a mutable lexical cell. Array wrappers log their calls. Distinct delegating generators share one underlying cursor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmShell
open Values (Text)
open SmDelegate (Shape Route produced terminal receipt supply supplied)

inductive Source where
  | range (limit : Nat)
  | array (wrapped : Bool) (items : List Nat)
  deriving Lean.ToExpr

inductive Entry where
  | base | own | inherited
  deriving Lean.ToExpr

inductive Method where
  | native | patched | finish (v : Nat)
  deriving Lean.ToExpr

inductive Target where
  | inner | primary | sibling | viaOriginal
  deriving Lean.ToExpr

inductive Cursor where
  | start | waiting (redirect : Bool) | closed

structure Frame where
  input : Source
  entry : Entry
  holding : Method := .native
  primary : Cursor := .start
  sibling : Cursor := .start
  nextIndex : Nat := 0
  calls : Nat := 0
  log : Text := []

structure ResultCell where
  shape : Shape
  patched : Bool := false
  deriving DecidableEq, Lean.ToExpr

inductive Instruction where
  | create (source : Source) (entry : Entry)
  | replace (fn : Method)
  | check (who : Target) (expect : ResultCell)
  | saw (text : Text)
  deriving Lean.ToExpr

abbrev Program := List Instruction

def indexed : List Nat → Nat → Option Nat
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => indexed xs i

def Source.slot : Source → Nat → Option Nat
  | .range n,i => if i < n then some i else none
  | .array _ xs,i => indexed xs i

def Source.route : Source → Route
  | .range _ => .direct
  | .array _ _ => .separate

def Source.observable : Source → Bool
  | .array true _ => true
  | _ => false

def Cursor.first : Cursor → Bool
  | .start => true
  | _ => false

def Cursor.redirect (c : Cursor) (entry : Entry) :=
  match c with
  | .closed => false
  | .waiting saved => saved
  | .start =>
    match entry with
    | .own | .inherited => true
    | .base => false

def delegateCall (s : Frame) (c : Cursor) :=
  if c.redirect s.entry then s.holding else .native

def visible (s : Frame) : Target → Method
  | .viaOriginal => .native
  | .inner =>
    match s.entry with
    | .base => .native
    | _ => s.holding
  | .primary | .sibling =>
    match s.entry with
    | .inherited => s.holding
    | _ => .native

def invoke (s : Frame) : Method → ResultCell × Frame
  | .native =>
    match s.input.slot s.nextIndex with
    | none => (⟨terminal none,false⟩,s)
    | some n => (⟨produced n,false⟩,{s with nextIndex := s.nextIndex + 1})
  | .patched => (⟨⟨none,none⟩,true⟩,s)
  | .finish n => (⟨terminal (some n),false⟩,s)

theorem ordinary_next (s : Frame) {v : Nat} (seen : s.input.slot s.nextIndex = some v) :
    invoke s .native = (⟨produced v,false⟩,{s with nextIndex := s.nextIndex+1}) := by
  rw [invoke,seen]

theorem saved_binding (s : Frame) (next : Method) :
    delegateCall {s with entry := .base, holding := next} (.waiting true) = next ∧
    delegateCall {s with entry := .inherited, holding := next} (.waiting false) = .native ∧
    (invoke s .patched).2 = s ∧
    visible {s with entry := .inherited, holding := next} .viaOriginal = .native := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.SmShell
