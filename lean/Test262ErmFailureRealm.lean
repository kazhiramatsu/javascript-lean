import Test262ErmStateAwait

/-!
Thrown objects. Create a fresh Test262Error inline or retain the two objects from an outer lexical environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFailure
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

abbrev lex := ErmLocal.lex

inductive Which where
  | first
  | second
  deriving Repr, Lean.ToExpr

def Which.name : Which → String
  | .first => "firstDisposeError"
  | .second => "secondDisposeError"

inductive Program where
  | single (value : Nat) (message : Text)
  | pair (x y : Text) (a b : Nat) (error suppressed : Which)
  deriving Repr, Lean.ToExpr

def Program.ctor : Program → ObjectId
  | .single .. => 34
  | .pair .. => 38

def Program.target : Program → String
  | .single .. => "Test262Error"
  | .pair .. => "SuppressedError"

structure Captured where
  first : ObjectId
  second : ObjectId
  deriving Repr, Lean.ToExpr

def Captured.pick (c : Captured) : Which → ObjectId
  | .first => c.first
  | .second => c.second

/-- sta.js supplies a plain constructor with its own prototype. Its
    instances get a writable message property. They are not native Errors. -/
def exceptionObject (message : Text) : Object :=
  ({prototype := some 35} : Object).put (key "message") (.fresh (.primitive (.text message)))

def create (h : World) (message : Text) : Option (ObjectId × World) := do
  guard (load .async h 2 "Test262Error" = some (.object 34))
  guard (load .async h 34 "prototype" = some (.object 35))
  let (i,t) := h.allocate (exceptionObject message)
  guard (load .async t i "constructor" = some (.object 34))
  guard (load .async t i "message" = some (.primitive (.text message)))
  guard (t.extra.errorData i = false)
  return (i,t)

theorem created {h message i t} (ok : create h message = some (i,t)) :
    Reads .async h 2 "Test262Error" (.object 34) ∧
    Reads .async h 34 "prototype" (.object 35) ∧
    h.allocate (exceptionObject message) = (i,t) ∧ h.node i = none ∧
    t.node i = some (exceptionObject message) ∧ t.extra.errorData i = false ∧
    Reads .async t i "constructor" (.object 34) ∧
    Reads .async t i "message" (.primitive (.text message)) := by
  obtain ⟨_,name,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,msg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,plain,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp name),load_iff.mp (gate.mp proto),rfl,
    h.allocate_fresh (exceptionObject message),h.node_allocate (exceptionObject message),gate.mp plain,load_iff.mp (gate.mp ctor),
    load_iff.mp (gate.mp msg)⟩

def capture (h : World) : Program → Option (Option Captured × World)
  | .single .. => some (none,h)
  | .pair x y .. => do
    let (i,t) ← create h x
    let (j,u) ← create t y
    guard (i ≠ j)
    return (some ⟨i,j⟩,u)

def method (name : String) (n : Nat) (v : Option String) : ResourceEffect.Op :=
  .variableDef name (.init (.fresh ⟨some ("value",num n),[.method .async ⟨false,.fail v⟩]⟩))

def aliasCell (c : Captured) (w : Which) : ResourceEffect.Op :=
  .variableDef w.name (.init (.literal (.object (c.pick w))))

def setup (p : Program) (c : Option Captured) (h : World) : Option Frame :=
  match p,c with
  | .single n _,none =>
    ErmLocal.runLocal .async ["stack","disposable"]
      [ErmLocal.stack .async,method "disposable" n none,ErmLocal.useName "disposable"] h
  | .pair _ _ a b ..,some pair =>
    ErmLocal.runLocal .async ["firstDisposeError","secondDisposeError","stack",
      "firstDisposable","secondDisposable"]
      [aliasCell pair .first,aliasCell pair .second,ErmLocal.stack .async,
        method "firstDisposable" a (some Which.first.name),
        method "secondDisposable" b (some Which.second.name),
        ErmLocal.useName "firstDisposable",ErmLocal.useName "secondDisposable"] h
  | _,_ => none

end JsProof.Test262.ErmFailure
