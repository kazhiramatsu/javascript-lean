import Test262ErmExceptionsPrepare
import Test262ErmExceptionsSingle

/-!
First observe the class of the wrapper, then invoke the same code again and inspect the new exception in catch.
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

def begin (k : Target) (p : Pair) (c : Captured) (h : World) : Option Scope :=
  match k with
  | .prior => lexical true p c h
  | .both => lexical false p c h
  | .stack => startStack p c h

def execute (k : Target) (p : Pair) (c : Captured) (h : World) : Option (ObjectId × World) := do
  let s ← begin k p c h
  release s (ResourceEffect.sync s.env)

def Drained (k : Target) (p : Pair) (c : Captured) (h : World) (i : ObjectId) (t : World) : Prop :=
  ∃ s, begin k p c h = some s ∧ Resources.Drained (A := V) 39
    (ResourceEffect.sync s.env) s.entries s.prior s.world (.error (.object i),t)

theorem drained {k p c h i t} (ok : execute k p c h = some (i,t)) :
    Drained k p c h i t := by
  obtain ⟨s,init,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨s,init,released last⟩

def fields (h : World) (i : ObjectId) (c : Captured) (a b : Which) : Option Unit := do
  ResourceEffect.wrapper .sync h i
  guard (load .sync h i "error" = some (.object (c.pick a)))
  guard (load .sync h i "suppressed" = some (.object (c.pick b)))

theorem seen {h i c a b} (ok : fields h i c a b = some ()) :
    h.extra.errorData i = true ∧
    (∃ obj, h.node i = some obj ∧ Prototypes.leads h obj.prototype 39) ∧
    Reads .sync h i "error" (.object (c.pick a)) ∧
    Reads .sync h i "suppressed" (.object (c.pick b)) := by
  obtain ⟨⟨⟩,is,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,err,prev⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨native,o,node,walk,_⟩ := ResourceEffect.ancestry is
  exact ⟨native,⟨o,node,walk⟩,load_iff.mp (gate.mp err),load_iff.mp (gate.mp prev)⟩

def pair (k : Target) (p : Pair) (h : World) : Option World := do
  let (c,u) ← capture k p h
  let (i,a) ← execute k p c u
  check a i "SuppressedError" 38
  let (j,t) ← execute k p c a
  guard (i ≠ j)
  fields t j c p.error p.suppressed
  pure t

structure Twice (k : Target) (p : Pair) (h t : World) : Prop where
  order : ∃ c u i a j, capture k p h = some (c,u) ∧
    Drained k p c u i a ∧ check a i "SuppressedError" 38 = some () ∧
    Drained k p c a j t ∧ i ≠ j ∧ t.extra.errorData j = true ∧
    (∃ obj, t.node j = some obj ∧ Prototypes.leads t obj.prototype 39) ∧
    Reads .sync t j "error" (.object (c.pick p.error)) ∧
    Reads .sync t j "suppressed" (.object (c.pick p.suppressed))

theorem repeated {k p h t} (ok : pair k p h = some t) : Twice k p h t := by
  obtain ⟨⟨c,u⟩,saved,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,a⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,b⟩,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,diff,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,fields,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨c,u,i,a,j,saved,drained one,ctor,drained two,gate.mp diff,seen fields⟩

def run (p : Program) : Option World := do
  guard (ErmAdopt.unique p.names)
  let h ← user p.before false ErmSync.realm
  let t ← user p.after true h
  let a ← one p.raised t
  let b ← scalar p.scalar a
  let c ← pair .prior p.prior b
  pair .both p.both c

def Execution (p : Program) (z : World) : Prop :=
  ErmAdopt.unique p.names = true ∧
    ∃ h t a b c, Raised p.before false ErmSync.realm h ∧ Raised p.after true h t ∧
      One p.raised t a ∧ scalar p.scalar a = some b ∧
      Twice .prior p.prior b c ∧ Twice .both p.both c z

theorem executed {p z} (ok : run p = some z) : Execution p z := by
  obtain ⟨_,unique,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,thrown,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,invalid,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,prior,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp unique,h,t,a,b,c,raised first,raised second,single thrown,invalid,
    repeated prior,repeated last⟩

def Runs (p : Program) := ∃ h, run p = some h ∧ Execution p h
def approved (p : Program) := (run p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    cases answer : run p with
    | none => rw [approved,answer] at ok; cases ok
    | some s => exact ⟨s,answer,executed answer⟩
  · rintro ⟨s,h,_⟩; rw [approved,h]; rfl

end JsProof.Test262.ErmExceptions
