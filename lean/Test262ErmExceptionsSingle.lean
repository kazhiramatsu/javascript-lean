import Test262ErmExceptionsCall

/-!
Before acquisition, after acquisition, callback failure and invalid primitive acquisition each have their own transition.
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

def install (p : User) (after : Bool) (f : Frame) : Option (List Entry × Frame) :=
  if after then do
    let (x,u) ← acquire f "x" .sync (ErmLocal.Resource.literal ⟨p.value,p.returned⟩ .sync)
    pure ([x.entry],u)
  else some ([],f)

def user (p : User) (after : Bool) (h : World) : Option World := do
  let f ← ErmLocal.frame .sync ["x"] h
  let (es,u) ← install p after f
  let (i,a) ← create u.heap p.message
  let (j,t) ← release ⟨u.env,es,.error (.object i),a⟩ (ResourceEffect.sync u.env)
  guard (j = i)
  check t j "Test262Error" 34
  pure t

def Raised (p : User) (after : Bool) (h t : World) : Prop :=
  ∃ f es u i a, ErmLocal.frame .sync ["x"] h = some f ∧ install p after f = some (es,u) ∧
    create u.heap p.message = some (i,a) ∧
    Resources.Drained (A := V) 39 (ResourceEffect.sync u.env) es (.error (.object i)) a (.error (.object i),t) ∧
    check t i "Test262Error" 34 = some ()

theorem raised {p after h t} (ok : user p after h = some t) : Raised p after h t := by
  obtain ⟨f,before,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨es,u⟩,enter,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,a⟩,born,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,z⟩,cleanup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,type,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  rw [gate.mp same] at cleanup type
  exact ⟨f,es,u,i,a,before,enter,born,released cleanup,type⟩

theorem early (p : User) (f : Frame) : install p false f = some ([],f) := rfl

theorem late {p f es u} (ok : install p true f = some (es,u)) :
    ∃ x : Ticket, es = [x.entry] ∧
      ErmFlow.Registered f "x" .sync (ErmLocal.Resource.literal ⟨p.value,p.returned⟩ .sync) x u := by
  obtain ⟨⟨x,t⟩,registration,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨x,rfl,registered registration⟩

def one (p : Fresh) (h : World) : Option World := do
  let f ← ErmLocal.frame .sync ["x"] h
  let (x,u) ← acquire f "x" .sync (failing p.value none)
  let (i,t) ← release ⟨u.env,[x.entry],.ok .undef,u.heap⟩ (fail p.message u.env)
  check t i "Test262Error" 34
  pure t

def One (p : Fresh) (h t : World) : Prop :=
  ∃ f x u i, ErmLocal.frame .sync ["x"] h = some f ∧
    ErmFlow.Registered f "x" .sync (failing p.value none) x u ∧
    Resources.Drained (A := V) 39 (fail p.message u.env) [x.entry] (.ok .undef) u.heap (.error (.object i),t) ∧
    check t i "Test262Error" 34 = some ()

theorem single {p h t} (ok : one p h = some t) : One p h t := by
  obtain ⟨f,before,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,entered,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,a⟩,exit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,check,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,x,u,i,before,registered entered,released exit,check⟩

def scalar (n : Nat) (h : World) : Option World := do
  guard (load .sync h 2 "TypeError" = some (.object 20))
  let f ← ErmLocal.frame .sync ["x"] h
  let (.typeError,u) ← Resources.select (hooks f.env) .sync (num n) f.heap | none
  pure u

theorem refused (n : Nat) (env : Env) (h : World) :
    Resources.select (hooks env) .sync (num n) h = some (.typeError,h) := rfl

end JsProof.Test262.ErmExceptions
