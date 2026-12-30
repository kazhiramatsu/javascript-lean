import Test262ErmAbrupt

/-!
Distinct object identities and the primitive value undefined are both legal throw operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSuppressed
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmAbrupt (Block Wave Delay Decl Unwinds Handled Bound)

abbrev lex := ErmAbrupt.lex

inductive ValueSource where
  | object (message : Text)
  | undefined
  deriving Repr, Lean.ToExpr

inductive Exit where
  | resources (first : Family) (async : Bool) (x y : Nat)
  | user (x : Nat)
  deriving Repr, Lean.ToExpr

inductive Role where
  | error
  | suppressed
  deriving Repr, Lean.ToExpr

structure Program where
  earlier : ValueSource
  later : ValueSource
  exit : Exit
  current : Role
  prior : Role
  deriving Repr, Lean.ToExpr

structure Capture where
  err : V
  prev : V

def Capture.get (c : Capture) : Role → V
  | .error => c.err
  | .suppressed => c.prev

def Exit.key (exit : Exit) (role : Role) : String :=
  match exit,role with
  | .resources ..,.error => "firstDisposeError"
  | .resources ..,.suppressed => "secondDisposeError"
  | .user _,.error => "disposeError"
  | .user _,.suppressed => "userCodeError"

def Exit.delay : Exit → Delay
  | .resources _ true .. => .once
  | _ => .now

def seedValue (h : World) (v : ValueSource) : Option (V × World) := do
  match v with
  | .object msg =>
    let (e,t) ← ErmFailure.create h msg
    pure (.object e,t)
  | .undefined =>
    guard (load .async h 2 "undefined" = some .undef)
    pure (.undef,h)

/-- Bind the two independent lexical values in source order.
    The second disposal throws the first declared variable. If user
    code throws, that exception is the earlier of the two throws. -/
def capture (p : Program) (h : World) : Option (Capture × World) := do
  let (a,t) ← seedValue h p.earlier
  let (b,u) ← seedValue t p.later
  match p.exit with
  | .user _ => pure (⟨b,a⟩,u)
  | _ => pure (⟨a,b⟩,u)

def cells (p : Program) (c : Capture) (h : World) : Option Frame := do
  let current := p.exit.key .error
  let prior := p.exit.key .suppressed
  let names := match p.exit with | .user _ => ["x"] | _ => ["x","y"]
  let f ← ErmLocal.frame .async (current::prior::names) h
  let t ← ResourceEffect.assign f current c.err
  ResourceEffect.assign t prior c.prev

def primary (k : Family) (n : Nat) (p : Program) : ErmAbrupt.Decl :=
  ⟨k,n,k,.named false (p.exit.key .error)⟩

def secondary (async : Bool) (n : Nat) (p : Program) : ErmAbrupt.Decl :=
  ⟨.async,n,.async,.named async (p.exit.key .suppressed)⟩

def setup (p : Program) (c : Capture) (h : World) : Option Block := do
  let f ← cells p c h
  match p.exit with
  | .resources first async x y =>
    let (a,t) ← ErmAbrupt.bind f "x" (primary first x p)
    let (b,u) ← ErmAbrupt.bind t "y" (secondary async y p)
    pure ⟨u,.ok .undef,[b,a]⟩
  | .user x =>
    let (a,t) ← ErmAbrupt.bind f "x" (primary .async x p)
    let e ← ResourceEffect.lookup t.env t.heap (p.exit.key .suppressed)
    pure ⟨t,.error e,[a]⟩

theorem two {p : Program} {c h b k async x y} (shape : p.exit = .resources k async x y)
    (ok : setup p c h = some b) :
    ∃ f u v i j, cells p c h = some f ∧ Bound f "x" (primary k x p) i u ∧
      Bound u "y" (secondary async y p) j v ∧ b = ⟨v,.ok .undef,[j,i]⟩ := by
  obtain ⟨f,frame,rest⟩ := Assign.bind_some_iff.mp ok
  rw [shape] at rest
  obtain ⟨⟨i,u⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,v⟩,other,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,u,v,i,j,frame,ErmAbrupt.bound one,ErmAbrupt.bound other,rfl⟩

theorem prior_throw {p : Program} {c h b x} (shape : p.exit = .user x)
    (ok : setup p c h = some b) :
    ∃ f i u e, cells p c h = some f ∧ Bound f "x" (primary .async x p) i u ∧
      Reads u.env.family u.heap u.env.scope "userCodeError" e ∧ b = ⟨u,.error e,[i]⟩ := by
  obtain ⟨f,frame,rest⟩ := Assign.bind_some_iff.mp ok
  rw [shape] at rest
  obtain ⟨⟨i,u⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨e,read,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have looked := (ResourceEffect.looked_up read).2
  exact ⟨f,i,u,e,frame,ErmAbrupt.bound one,looked,rfl⟩

end JsProof.Test262.ErmSuppressed
