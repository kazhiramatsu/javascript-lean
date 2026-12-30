import Test262RegExpFlagViewsData

/-! A native property access resolves the getter on the prototype
chain. A borrowed call snapshots the accessor and checks Function
prototype call before brand or trap behavior can be observed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagViews
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlags.Through (walk Visited exactWalk)
open Strings.Protocol (flags)
open RegExpModifier (Source)

inductive View where
  | prototype
  | native (s : Source)
  | generic (a : Arg)
  deriving Lean.ToExpr

def proxyFlags (x : Trap) (h : World) :=
  (walk x.read x.wrapper RegExpFlags.order h).map
    (Outcome.map fun s => Objects.Value.primitive (.text s))

def inspect (r : StringFlags.Realm) (p : Packet) (h : World) :=
  match p.trap with
  | some x => proxyFlags x h
  | none => RegExpFlags.run (StringFlags.getter r.scope) 3 h p.self

def Inspected (r : StringFlags.Realm) (p : Packet) (h : World) (out : Outcome State Objects.Value) :=
  match p.trap with
  | some x => ∃ v, Visited x.read x.wrapper RegExpFlags.order h v ∧
      v.map (fun s => Objects.Value.primitive (.text s)) = out
  | none => RegExpFlags.Executed (StringFlags.getter r.scope) 3 h p.self out

theorem inspected (ok : inspect r p h = some out) : Inspected r p h out := by
  unfold Inspected
  unfold inspect at ok
  cases c : p.trap with
  | none => rw [c] at ok;exact RegExpFlags.run_iff.mp ok
  | some x =>
    rw [c] at ok
    obtain ⟨_,run,e⟩ := Assign.map_some ok
    exact ⟨_,exactWalk run,e⟩

def borrow (r : StringFlags.Realm) (a : Arg) := do
  let p := build r.heap a
  let (_,h) ← extract p.heap .flags
  if (callVia .flags).check h && trapReady r.heap {p with heap := h}
  then inspect r p h else none

def Borrowed (r : StringFlags.Realm) (a : Arg) (out : Outcome State Objects.Value) :=
  let p := build r.heap a
  ∃ i h, Extracted p.heap .flags i h ∧ (callVia .flags).Read h ∧
    TrapReady r.heap {p with heap := h} ∧ Inspected r p h out

theorem borrowed (ok : borrow r a = some out) : Borrowed r a out := by
  unfold borrow at ok
  obtain ⟨⟨j,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  dsimp only at ok
  split at ok
  next valid =>
    obtain ⟨path,trap⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨j,t,extracted made,Lookup.read path,checked trap,inspected ok⟩
  next => cases ok

def view (r : StringFlags.Realm) : View → Option (Outcome State Objects.Value × StringFlags.Scope)
  | .prototype => do
    if resolve r.heap [RegExpModifier.ctorName,RegExpModifier.proto] then
      return (← StringFlags.read r.scope r.heap prototype flags,r.scope)
    else none
  | .native s => do
    let (i,t) ← create r s
    return (← StringFlags.read t.scope t.heap i flags,t.scope)
  | .generic a => do return (← borrow r a,r.scope)

def Viewed (r : StringFlags.Realm) (v : View) (out : Outcome State Objects.Value)
    (scope : StringFlags.Scope) :=
  match v with
  | .prototype => Resolved r.heap [RegExpModifier.ctorName,RegExpModifier.proto] ∧ scope = r.scope ∧
    RegExpFlags.Accessed (StringFlags.getter r.scope) StringFlags.accessor 3 r.heap prototype flags out
  | .native s => ∃ i t, Created r s i t ∧ scope = t.scope ∧
    RegExpFlags.Accessed (StringFlags.getter t.scope) StringFlags.accessor 3 t.heap i flags out
  | .generic a => Borrowed r a out ∧ scope = r.scope

theorem viewed (ok : view r v = some (out,scope)) : Viewed r v out scope := by
  cases v with
  | prototype =>
    rw [view] at ok
    split at ok
    next path =>
      obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨resolved path,rfl,RegExpFlags.access_iff.mp seen⟩
    next => cases ok
  | native s =>
    obtain ⟨⟨i,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨i,t,created made,rfl,RegExpFlags.access_iff.mp seen⟩
  | generic a =>
    obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨borrowed hit,rfl⟩

end JsProof.Test262.RegExpFlagViews
