import Test262HarnessSelfFormat

/-!
The callable check precedes invocation. Return in the inner catch
bypasses the diagnostic for a callback returning normally. Equal names
select a different diagnostic only after an identity comparison failed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Body where
  | empty
  | primitive (v : Datum)
  | construct (ctor : Path)
  deriving Lean.ToExpr

inductive Throws where
  | noneGiven
  | singleFunction
  | malformed (ctor : Path) (arg : Atom)
  | callback (ctor : Path) (body : Body) (message : Option Text)
  deriving Lean.ToExpr

def Body.invoke (strict : Bool) : Body → Action
  | .empty => normal
  | .primitive v => fun s => some (.thrown (.primitive v),s)
  | .construct path => fun s => do
    let f ← resolve strict s path
    let (v,t) ← make s f []
    return (.thrown v,t)

def readName (h : World) (v : V) : Option Text := do
  let .primitive (.text t) ← property h v "name" | none
  return t

def wrong (pre expected actual : Text) : Text :=
  pre ++ ascii "Expected a " ++ expected ++
    (if expected = actual then ascii " but got a different error constructor with the same name"
     else ascii " but got a " ++ actual)

def catches (strict : Bool) (expected : V) (pre : Text) : Action := fun s => do
  let v ← fetch strict "thrown" s
  match v with
  | .object _ =>
    let ctor ← property s v "constructor"
    if equal ctor expected then return (.returned .undef,s)
    let want ← readName s expected
    let got ← readName s ctor
    failWith (wrong pre want got) s
  | _ => failWith (pre ++ ascii "Thrown value was not an object!") s

def invoke (strict : Bool) (body : Body) (expected : V) (pre : Text) : Action :=
  TryFlow.run .undef (body.invoke strict)
    (some (TryCatch.catchAs "thrown" (catches strict expected pre))) none

def checkThrow (strict : Bool) (body : Body) (expected : V) (pre : Text) : Action :=
  fun s => do
    let (out,t) ← invoke strict body expected pre s
    match out with
    | .returned .undef => normal t
    | .thrown e => return (.thrown e,t)
    | .normal _ =>
      let name ← readName t expected
      failWith (pre ++ ascii "Expected a " ++ name ++
        ascii " to be thrown but no exception was thrown at all") t
    | _ => none

def badArguments : Action :=
  failWith (ascii "assert.throws requires two arguments: the error constructor and a function to run")

def functionObject : Object := {prototype := some 27}

def Throws.run (strict : Bool) : Throws → Action
  | .noneGiven => badArguments
  | .singleFunction => fun h => badArguments (h.allocate functionObject).2
  | .malformed name arg => fun h => do
    let _ ← resolve strict h name
    let (v,s) ← eval strict h arg
    guard (!callable v)
    badArguments s
  | .callback name body message => fun h => do
    let expected ← resolve strict h name
    let pre := match message with | some t => t ++ [32] | none => []
    checkThrow strict body expected pre (h.allocate functionObject).2

theorem invocation {strict body expected pre s out}
    (ok : invoke strict body expected pre s = some out) :
    TryFlow.Execution .undef (body.invoke strict)
      (some (TryCatch.catchAs "thrown" (catches strict expected pre))) none s out :=
  TryFlow.run_iff.mp ok

theorem different_constructor {strict expected pre s x ctor expectedName actualName}
    (seen : fetch strict "thrown" s = some (.object x))
    (got : property s (.object x) "constructor" = some ctor) (ne : ctor ≠ expected)
    (left : readName s expected = some expectedName)
    (right : readName s ctor = some actualName) :
    catches strict expected pre s = failWith (wrong pre expectedName actualName) s := by
  have off : equal ctor expected = false :=
    Bool.eq_false_iff.mpr (fun h => ne ((same_iff ..).mp h))
  rw [catches,seen,Option.bind_eq_bind,Option.bind_some]
  change (property s (.object x) "constructor" >>= _) = _
  rw [got,Option.bind_eq_bind,Option.bind_some,off]
  change (readName s expected >>= _) = _
  rw [left,Option.bind_eq_bind,Option.bind_some]
  change (readName s ctor >>= _) = _
  rw [right]
  rfl

theorem accepted_constructor {strict expected pre s x}
    (seen : fetch strict "thrown" s = some (.object x))
    (got : property s (.object x) "constructor" = some expected) :
    catches strict expected pre s = some (.returned .undef,s) := by
  rw [catches,seen,Option.bind_eq_bind,Option.bind_some]
  change (property s (.object x) "constructor" >>= _) = _
  rw [got,Option.bind_eq_bind,Option.bind_some,(same_iff expected expected).mpr rfl]
  rfl

end JsProof.Test262.HarnessSelf
