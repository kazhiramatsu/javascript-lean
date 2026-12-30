import Test262ErmExceptionsCall

/-!
Keep the two thrown objects across calls. User-code errors are allocated before disposal errors, then bound to canonical roles. Lexical and explicit stacks consume the same drain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmExceptions
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFailure (Captured Which create)
open ErmFlow (acquire registered)
open UsingRun (Ticket)
open Resources (Entry Invocation)

def capture (k : Target) (p : Pair) (h : World) : Option (Captured × World) := do
  let prior := k == .prior
  let (i,t) ← create h (if prior then p.second else p.first)
  let (j,u) ← create t (if prior then p.first else p.second)
  guard (i ≠ j)
  let c : Captured := if prior then ⟨j,i⟩ else ⟨i,j⟩
  pure (c,u)

theorem captured {k p h c u} (ok : capture k p h = some (c,u)) :
    ∃ i j t, create h (if k == .prior then p.second else p.first) = some (i,t) ∧
      create t (if k == .prior then p.first else p.second) = some (j,u) ∧ i ≠ j ∧
      c = (if k == .prior then ⟨j,i⟩ else ⟨i,j⟩) := by
  obtain ⟨⟨i,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,z⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ne,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨i,j,t,first,second,gate.mp ne,rfl⟩

def aliases (names : List String) (c : Captured) (h : World) :=
  runLocal .sync (Which.first.name::Which.second.name::names)
    [ErmFailure.aliasCell c .first,ErmFailure.aliasCell c .second] h

def lexical (prior : Bool) (p : Pair) (c : Captured) (h : World) : Option Scope := do
  let f ← aliases ["x","y"] c h
  let (x,u) ← acquire f "x" .sync (failing p.a (some Which.first.name))
  if prior then
    let e ← ResourceEffect.ref u.env u.heap Which.second.name
    guard (e = c.second)
    pure ⟨u.env,[x.entry],.error (.object e),u.heap⟩
  else
    let (y,t) ← acquire u "y" .sync (failing p.b (some Which.second.name))
    pure ⟨t.env,[y.entry,x.entry],.ok .undef,t.heap⟩

inductive Lexical (p : Pair) (c : Captured) (h : World) : Bool → Scope → Prop where
  | prior {x : Ticket} : aliases ["x","y"] c h = some f →
      ErmFlow.Registered f "x" .sync (failing p.a (some Which.first.name)) x u →
      ResourceEffect.ref u.env u.heap Which.second.name = some c.second →
      Lexical p c h true ⟨u.env,[x.entry],.error (.object c.second),u.heap⟩
  | both {x y : Ticket} : aliases ["x","y"] c h = some f →
      ErmFlow.Registered f "x" .sync (failing p.a (some Which.first.name)) x u →
      ErmFlow.Registered u "y" .sync (failing p.b (some Which.second.name)) y t →
      Lexical p c h false ⟨t.env,[y.entry,x.entry],.ok .undef,t.heap⟩

theorem opened {k p c h s} (ok : lexical k p c h = some s) : Lexical p c h k s := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
  cases k with
  | true =>
    obtain ⟨e,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have same := gate.mp hit
    subst e
    exact .prior init (registered first) read
  | false =>
    obtain ⟨⟨y,t⟩,second,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact .both init (registered first) (registered second)

def operations (p : Pair) : List ResourceEffect.Op :=
  [stack .sync,
    .variableDef "firstDisposable" (.init (.fresh (failing p.a (some Which.first.name)))),
    .variableDef "secondDisposable" (.init (.fresh (failing p.b (some Which.second.name)))),
    useName "firstDisposable",useName "secondDisposable"]

def startStack (p : Pair) (c : Captured) (h : World) : Option Scope := do
  let f ← aliases ["stack","firstDisposable","secondDisposable"] c h
  let u ← ResourceEffect.run (operations p) f
  let i ← resolve u "stack" "dispose"
  let (.normal es,t) := Resources.beginDispose .sync (.object i) u.heap | none
  pure ⟨u.env,es,.ok .undef,t⟩

theorem stack_started {p c h s} (ok : startStack p c h = some s) :
    ∃ f u i es t, aliases ["stack","firstDisposable","secondDisposable"] c h = some f ∧
      ResourceEffect.Trace (operations p) f u ∧ resolve u "stack" "dispose" = some i ∧
      Resources.beginDispose .sync (.object i) u.heap = (.normal es,t) ∧
      s = ⟨u.env,es,.ok .undef,t⟩ := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,add,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,call,last⟩ := Assign.bind_some_iff.mp rest
  cases reached : Resources.beginDispose .sync (.object i) u.heap with
  | mk r t =>
    rw [reached] at last
    cases r <;> cases last
    exact ⟨f,u,i,_,t,init,ResourceEffect.executed add,call,reached,rfl⟩

end JsProof.Test262.ErmExceptions
