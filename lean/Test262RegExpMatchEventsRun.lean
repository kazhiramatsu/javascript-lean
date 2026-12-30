import Test262RegExpMatchEventsAction

/-! The endpoint for each row carries the exact heap into the next
reset. Exhaustion, missing callbacks and abrupt completions cannot
certify a successful assertion sequence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def step (p : Header) (h : World) (row : Row) : Option World := do
  let (s,t) ← prepare p row.inputs h
  let (x,u) ← openMatch p s t
  let (.normal v,w) ← resume p s x u | none
  finish p s x row.observe v w

def Step (p : Header) (h : World) (row : Row) (z : World) :=
  ∃ s t x u v w, Prepared p row.inputs h s t ∧ Opened p s t x u ∧
    RegExpMatchLens.Executed (response p s) (library p s) t (.object s.receiver)
      (text s.subject) (.normal v,w) ∧ Finished p s x row.observe v w z

theorem stepped (ok : step p h row = some z) : Step p h row z := by
  obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  split at f
  next _ _ eq =>
    cases eq
    exact ⟨_,_,_,_,_,_,prepared a,opened c,executed (opened c) e,finished f⟩
  next => cases f

def execute (p : Header) : World → List Row → Option World
  | h,[] => some h
  | h,x::xs => do execute p (← step p h x) xs

inductive Ran (p : Header) : World → List Row → World → Prop where
  | done : Ran p h [] h
  | next : Step p h x t → Ran p t xs u → Ran p h (x::xs) u

theorem ran (ok : execute p h xs = some out) : Ran p h xs out := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨_,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped one) (ih tail)

def run (p : Program) := do execute p.header (← setup p.header) p.rows
def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ h t, Ready p.header h ∧ Ran p.header h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp hit
    exact ⟨_,_,ready a,ran b⟩

end JsProof.Test262.RegExpMatchEvents
