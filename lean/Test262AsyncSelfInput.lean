import Test262AsyncSelfGuard

/-!
Synchronous helper arguments and abrupt then property calls. Return null and return undefined fail before Get. A plain object or function with no then fails during Call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

inductive Value where
  | null
  | object
  | text (s : Text)
  | index (n : Nat)
  | undefined
  | missing
  | closure
  deriving Lean.ToExpr

def value (strict : Bool) (h : World) : Value → Option (V × World)
  | .null => some (.primitive .null,h)
  | .index n => some (num n,h)
  | .text s => some (.primitive (.text s),h)
  | .object => HarnessSelf.eval strict h .fresh
  | .undefined => do pure (← fetch strict "undefined" h,h)
  | .missing => some (.undef,h)
  | .closure => do
    let (i,t) := h.allocate HarnessSelf.functionObject
    pure (.object i,t)

inductive Fault where
  | notCoercible
  | notCallable
  deriving Lean.ToExpr, DecidableEq

/-- No source in this grammar changes an intrinsic prototype. The
    inherited then search for strings and numbers starts with an
    ordinary box. An index or length can never match this key. -/
def thenFault (v : V) (h : World) : Option (Fault × World) := do
  match v with
  | .primitive .null | .primitive .undef => pure (.notCoercible,h)
  | .object i =>
    guard (property h (.object i) "then" = some .undef)
    pure (.notCallable,h)
  | .primitive (.number _) | .primitive (.text _) =>
    let (i,t) := h.allocate HarnessSelf.plain
    guard (property t (.object i) "then" = some .undef)
    pure (.notCallable,t)
  | _ => none

inductive Faults (h : World) : V → Fault → World → Prop where
  | nil : Faults h (.primitive .null) .notCoercible h
  | noneGiven : Faults h .undef .notCoercible h
  | object : property h (.object i) "then" = some .undef → Faults h (.object i) .notCallable h
  | boxed : h.allocate HarnessSelf.plain = (i,t) →
      ((∃ n, v = .primitive (.number n)) ∨ ∃ s, v = .primitive (.text s)) →
      property t (.object i) "then" = some .undef → Faults h v .notCallable t

theorem fault {v h k t} (ok : thenFault v h = some (k,t)) : Faults h v k t := by
  cases v with
  | symbol => cases ok
  | object =>
    obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .object (gate.mp read)
  | primitive d =>
    cases d with
    | null => cases ok;exact .nil
    | undef => cases ok;exact .noneGiven
    | number n =>
      obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact .boxed rfl (.inl ⟨n,rfl⟩) (gate.mp read)
    | text s =>
      obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact .boxed rfl (.inr ⟨s,rfl⟩) (gate.mp read)
    | _ => cases ok

def badThen (strict : Bool) (v : Value) : Action := fun h => do
  let (x,a) ← value strict h v
  let (_,b) ← thenFault x a
  let (e,t) ← typeFailure strict b
  pure (.thrown e,t)

theorem then_error {strict v h out} (ok : badThen strict v h = some out) :
    ∃ x a k b e t, value strict h v = some (x,a) ∧ Faults a x k b ∧
      typeFailure strict b = some (e,t) ∧ out = (.thrown e,t) := by
  obtain ⟨⟨x,a⟩,given,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨k,b⟩,classification,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨e,t⟩,thrown,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨x,a,k,b,e,t,given,fault classification,thrown,rfl⟩

def report (strict : Bool) (name : String) : Action := fun h => do
  let e ← fetch strict "error" h
  let ctor ← fetch strict name h
  let b ← testInstance h ctor e
  let t ← push strict "doneValues" (flag b) h
  HarnessSelf.normal t

theorem reported {strict name h out} (ok : report strict name h = some out) :
    ∃ e ctor b t u, fetch strict "error" h = some e ∧ fetch strict name h = some ctor ∧
      HasInstance.ResultOf instanceOps h ctor e (.normal b,u) ∧
      Pushed strict "doneValues" (flag b) h t ∧ out = (.normal (some .undef),t) := by
  obtain ⟨e,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ctor,get,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,write,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,test⟩ := tested seen
  cases last
  exact ⟨e,ctor,b,t,u,read,get,test,pushed write,rfl⟩

end JsProof.Test262.AsyncSelf
