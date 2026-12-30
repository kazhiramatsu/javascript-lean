import Test262RegExpSearchTraceAction

/-! All rounds use one receiver and share the same global state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def step (p : Header) (i : ObjectId) (h : World) (x : Row) : Option World := do
  let (s,t) ← prepare p i x.inputs h
  let u ← search p s t
  observe p x u
  return u

def Step (p : Header) (i : ObjectId) (h : World) (x : Row) (u : World) :=
  ∃ s t, Prepared p i x.inputs h s t ∧ Searched p s t u ∧ Seen p x u

theorem stepped (ok : step p i h x = some u) : Step p i h x u := by
  obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  cases f
  exact ⟨_,_,prepared a,searched c,seen e⟩

def rows (p : Header) (i : ObjectId) : World → List Row → Option World
  | h,[] => some h
  | h,x::xs => do rows p i (← step p i h x) xs

inductive Ran (p : Header) (i : ObjectId) : World → List Row → World → Prop where
  | done : Ran p i h [] h
  | next : Step p i h x t → Ran p i t xs u → Ran p i h (x::xs) u

theorem ran (ok : rows p i h xs = some out) : Ran p i h xs out := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨_,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped one) (ih tail)

def run (p : Program) : Option World := do
  let (i,h) ← setup p.header.names
  rows p.header i h p.rows

def check (p : Program) := (run p).isSome
def Verified (p : Program) :=
  ∃ i h t, Ready p.header.names i h ∧ Ran p.header i h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    exact ⟨_,_,_,ready a,ran b⟩

end JsProof.Test262.RegExpSearchTrace
