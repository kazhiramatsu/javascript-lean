import Test262RegExpMatchEventsVars

/-! Live proxy target and handler slots are keyed by allocation
identity. When logging is disabled the trap still reads the flag,
forwards the property and undergoes the target invariant check. -/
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
open RegExpSearchTrace (plus Added added)

def link (j : ObjectId) : List ObjectId → Proxies.Link
  | [] => .ordinary
  | i::more => if j = i+3 then .live i (i+1) else link j more

theorem linked (ok : link j xs = .live i m) : j = i+3 ∧ m = i+1 ∧ i ∈ xs := by
  induction xs with
  | nil => cases ok
  | cons head tail ih =>
    rw [link] at ok
    split at ok
    next eq => cases ok;exact ⟨eq,rfl,.head _⟩
    next =>
      obtain ⟨a,b,c⟩ := ih ok
      exact ⟨a,b,.tail _ c⟩

def log (p : Header) (h : World) (k : Text) : Option World := do
  if ← enabled h p.enabled then
    record h p.names.log (← plus p.core.left [k,p.core.right])
  else return h

inductive Logged (p : Header) (h : World) (k : Text) : World → Prop where
  | skip : (binding p.enabled (flag false)).Read h → Logged p h k h
  | emit : (binding p.enabled (flag true)).Read h →
      Added p.core.left [k,p.core.right] s → Recorded h p.names.log s t → Logged p h k t

theorem logged (ok : log p h k = some t) : Logged p h k t := by
  obtain ⟨b,a,d⟩ := Assign.bind_some_iff.mp ok
  cases b with
  | false => cases d;exact .skip (enabled_ok a)
  | true =>
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    exact .emit (enabled_ok a) (added e) (recorded f)

def trap (p : Header) (h : World) (i : ObjectId) (k : Text) :
    Option (Objects.Value × World) := do
  StringMutation.read (← log p h k) i (.string k)

def Trapped (p : Header) (h : World) (i : ObjectId) (k : Text) (v : Objects.Value) (u : World) :=
  ∃ t, Logged p h k t ∧ Get getter t i (.string k) (.object i) 3 (.normal v,u)

theorem trapped (ok : trap p h i k = some (v,u)) : Trapped p h i k v u := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,logged a,StringMutation.read_iff.mp b⟩

def hooks (p : Header) (s : Site) : Proxies.Hooks State :=
  { Proxies.inert with
    link := fun _ j => link j s.bases
    lookup := fun h j method =>
      if method = .read ∧ resolve h [⟨j,key "get",.object (j+1)⟩] = true then
        (.normal (some (j+1)),h)
      else (.typeError,h)
    read := fun h f j i k recv =>
      if j = i+1 ∧ f = i+2 ∧ recv = .object (i+3) then
        match k with
        | .string name => invoke h (trap p h i name)
        | _ => (.typeError,h)
      else (.typeError,h) }

theorem dispatched (ok : (hooks p s).read h f j i k recv = (.normal v,t)) :
    j = i+1 ∧ f = i+2 ∧ recv = .object (i+3) ∧
      ∃ name, k = .string name ∧ Trapped p h i name v t := by
  unfold hooks at ok
  dsimp only at ok
  split at ok
  next a =>
    cases k with
    | string => exact ⟨a.1,a.2.1,a.2.2,_,rfl,trapped (invoked ok)⟩
    | symbol => cases ok
  next => cases ok

end JsProof.Test262.RegExpMatchEvents
