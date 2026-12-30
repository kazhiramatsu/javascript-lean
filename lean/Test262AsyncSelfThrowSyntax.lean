import Test262AsyncSelfDoneState

/-!
Only constructor identity accepts an error. Equal names on different function objects take the more specific failure path. Every new realm has its own intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfThrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)

-- Upper bound for an admitted callback spelling. The longest diagnostic
-- concatenation in this grammar contains at most two source substrings.
def lex (s : String) : Result Tokens :=
  if s.utf8ByteSize ≤ 1048576 then AsyncSelf.lex s else reject "syntax" "oversized async helper test"

inductive Scope where
  | plain
  | custom
  | shadow
  | realm
  | check
  deriving Lean.ToExpr, DecidableEq

def setup (strict : Bool) (kind : Scope) : Option World := do
  let h ← AsyncSelf.withDone strict 43
  match kind with
  | .plain => pure h
  | .custom => HarnessSelf.declare strict "MyError" (.object 18) h
  | .shadow =>
    let t ← HarnessSelf.Effect.eval strict h .capture
    pure (AsyncSelf.bind "TypeError" (.object 20) t)
  | .realm =>
    let ty ← fetch strict "TypeError" h
    pure (AsyncSelf.bind "realmGlobal" (.object 29) (AsyncSelf.bind "intrinsicTypeError" ty h))
  | .check => pure h

theorem inner {strict h} (ok : setup strict .shadow = some h) :
    fetch strict "intrinsicTypeError" h = some (.object 14) ∧
    fetch strict "TypeError" h = some (.object 20) := by
  cases strict <;> cases ok <;> exact ⟨rfl,rfl⟩

theorem otherRealm {strict h} (ok : setup strict .realm = some h) :
    resolve strict h .foreignType = some (.object 22) ∧
    fetch strict "TypeError" h = some (.object 14) := by
  cases strict <;> cases ok <;> exact ⟨rfl,rfl⟩

inductive Body where
  | synchronous (name : Path)
  | thenThrow (name : Path)
  | ordinary (value : AsyncSelf.Value)
  | field (value : AsyncSelf.Value)
  | native (name : Path)
  | asyncFn (body : HarnessSelf.Body)
  | pending
  deriving Lean.ToExpr

inductive Arg where
  | nonFunction (value : AsyncSelf.Value)
  | thenable
  | promise (msg : Text)
  | closure (body : Body)
  deriving Lean.ToExpr

inductive Request where
  | absent
  | single
  | pair (name : Path) (arg : Arg) (msg : Option Text)
  deriving Lean.ToExpr

inductive Check where
  | success
  | caught
  | helper
  deriving Lean.ToExpr, DecidableEq

structure Trial where
  request : Request
  check : Check
  deriving Lean.ToExpr

structure Program where
  scope : Scope
  items : List Trial
  deriving Lean.ToExpr

structure Target where
  constructor : V
  name : Text
  lead : Text

inductive Reason where
  | invalidCtor | invalidCallback
  | sync | nonThenable | badThen | normal | primitive | sameName | mismatch (actual : Text)
  deriving Lean.ToExpr, DecidableEq

def message (why : Reason) (name : Text) : Text :=
  let expected := ascii "Expected a " ++ name ++ ascii " to be thrown asynchronously"
  match why with
  | .invalidCtor => ascii "assert.throwsAsync called with an argument that is not an error constructor"
  | .invalidCallback => ascii "assert.throwsAsync called with an argument that is not a function"
  | .sync => expected ++ ascii " but the function threw synchronously"
  | .nonThenable => expected ++ ascii " but result was not a thenable"
  | .badThen => expected ++ ascii " but .then threw synchronously"
  | .normal => expected ++ ascii " but no exception was thrown at all"
  | .primitive => expected ++ ascii " but thrown value was not an object"
  | .sameName => expected ++ ascii " but got a different error constructor with the same name"
  | .mismatch actual => expected ++ ascii " but got a " ++ actual

inductive Verdict where
  | fail (reason : Reason)
  | ok

def judge (target : Target) (h : World) : Outcome → Option Verdict
  | .fulfilled _ => some (.fail .normal)
  | .rejected reason => do
    let v ← decode reason
    match v with
    | .object i =>
      let actual ← property h (.object i) "constructor"
      if equal actual target.constructor then pure .ok
      else
        let name ← readName h actual
        pure (.fail (if target.name = name then .sameName else .mismatch name))
    | _ => pure (.fail .primitive)

theorem matching {target h r} (ok : judge target h r = some .ok) :
    ∃ i, r = .rejected (.object i) ∧
      property h (.object i) "constructor" = some target.constructor := by
  cases r with
  | fulfilled => cases ok
  | rejected reason =>
    cases reason with
    | object i =>
      obtain ⟨ctor,read,rest⟩ :=
        (Assign.bind_some_iff (x := property h (.object i) "constructor")).mp ok
      cases same : equal ctor target.constructor with
      | true => exact ⟨i,rfl,read.trans (congrArg some ((same_iff _ _).mp same))⟩
      | false =>
        rw [same] at rest
        obtain ⟨_,_,last⟩ := (Assign.bind_some_iff (x := readName h ctor)).mp rest
        cases last
    | _ => cases ok

theorem collision {target h i ctor} (read : property h (.object i) "constructor" = some ctor)
    (diff : ctor ≠ target.constructor) (title : readName h ctor = some target.name) :
    judge target h (.rejected (.object i)) = some (.fail .sameName) := by
  change (property h (.object i) "constructor" >>= fun actual =>
    if equal actual target.constructor then some Verdict.ok
    else readName h actual >>= fun name =>
      some (.fail (if target.name = name then .sameName else .mismatch name))) = _
  rw [read]
  have ne (hit : equal ctor target.constructor = true) := diff ((same_iff _ _).mp hit)
  change (if equal ctor target.constructor then some Verdict.ok
    else readName h ctor >>= fun name =>
      some (.fail (if target.name = name then .sameName else .mismatch name))) = _
  rw [ite_eq_right ne,title]
  change some (Verdict.fail (if target.name = target.name then .sameName else .mismatch target.name)) = _
  rw [ite_eq_left rfl]

end JsProof.Test262.AsyncSelfThrow
