import Test262AsyncSelfDoneSetup

/-!
A literal then method is called directly. A native then instead queues the reaction and allocates a separate result promise. None of the admitted argument objects has a callable then on fulfillment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

inductive Expression where
  | literal (value : AsyncSelf.Value)
  | bool (b : Bool)
  | shared
  | error (msg : Text)
  deriving Lean.ToExpr

def eval (strict : Bool) (h : World) : Expression → Option (V × World)
  | .literal v => AsyncSelf.value strict h v
  | .bool b => some (flag b,h)
  | .shared => do pure (← fetch strict "someObject" h,h)
  | .error msg => AsyncSelf.failure strict msg h

inductive Invocation where
  | notCallable
  | incorrect (text : Text)
  | native (reject : Bool) (expr : Expression)
  | direct (reject : Bool) (b : Bool)
  deriving Lean.ToExpr

inductive Statement where
  | invoke (checkReturn : Bool) (fn : Invocation)
  | expect (count : Nat)
  | array (xs : List Expression)
  deriving Lean.ToExpr

structure Program where
  handler : Handler
  start : List Statement
  chain : List (List Statement)
  deriving Lean.ToExpr

inductive Resume where
  | listener
  | next (body : List Statement)
  | finish

abbrev Label := Resume × Nat
abbrev State := Machine Label

def attach (i : Nat) (k : Resume) (s : State) : Option (Nat × State) := do
  let (d,t) := reserve s
  let u ← subscribe i (k,d) t
  pure (d,u)

def callbackArgs : Outcome → Option (List V)
  | .fulfilled _ => some []
  | .rejected x => do pure [← decode x]

theorem noArgument (x) : callbackArgs (.fulfilled x) = some [] := rfl

theorem identity {x v} (ok : encode x = some v) :
    callbackArgs (.rejected v) = some [x] := by
  rw [callbackArgs,faithful ok]; rfl

def promise (strict : Bool) (reject : Bool) (expr : Expression) (s : State) : Option State := do
  let f ← fetch strict "Promise" s.world
  guard (property s.world f (if reject then "reject" else "resolve") =
    some (.object (if reject then 41 else 40)))
  let (x,h) ← eval strict s.world expr
  let v ← encode x
  let (j,b) := h.allocate {prototype := some 39}
  guard (property b (.object j) "then" = some (.object 42))
  let (i,t) := reserve {s with world := b}
  let settled ← settle i (if reject then .rejected v else .fulfilled v) t
  let (_,u) ← attach i .listener settled
  pure u

def direct (strict : Bool) (handler : Handler) (reject b : Bool) (s : State) : Option State := do
  let (f,h) := s.world.allocate HarnessSelf.functionObject
  let (j,t) := h.allocate {prototype := some 0, properties := [TryCatch.field "then" (.object f)]}
  guard (property t (.object j) "then" = some (.object f))
  report strict handler (if reject then [flag b] else []) {s with world := t}

theorem synchronous {strict handler reject b s t}
    (ok : direct strict handler reject b s = some t) :
    t.calls = s.calls ++ [if reject then [flag b] else []] ∧
    t.jobs = s.jobs ∧ t.host = s.host := by
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp ok
  have info := (reported last).2.2
  exact ⟨info.1,info.2.2,info.2.1⟩

def invoke (strict : Bool) (handler : Handler) (s : State) (fn : Invocation) : Option State := do
  let (v,h) ← AsyncSelf.value strict s.world (match fn with | .notCallable => .object | _ => .closure)
  guard (fetch strict "$DONE" h = some (.object 37))
  let s := {s with world := h}
  match fn with
  | .notCallable =>
    guard (HarnessSelf.callable v = false)
    let (e,w) ← AsyncSelf.failure strict AsyncSelf.wrongInput h
    report strict handler [e] {s with world := w}
  | .incorrect text =>
    let (.thrown e,w) ← AsyncSelf.badThen strict (.text text) h | none
    report strict handler [e] {s with world := w}
  | .native reject expr => promise strict reject expr s
  | .direct reject b => direct strict handler reject b s

def arguments (strict : Bool) : List Expression → World → Option (List V × World)
  | [],h => some ([],h)
  | x::xs,h => do
    let (v,t) ← eval strict h x
    let (vs,u) ← arguments strict xs t
    pure (v::vs,u)

def execute (strict : Bool) (a : Handler) (s : State) : Statement → Option State
  | .invoke observe fn => do
    let expected ← if observe then fetch strict "undefined" s.world else some .undef
    let t ← invoke strict a s fn
    let (.normal (some result),h) ← HarnessSelf.normal t.world | none
    guard (!observe || returns .same expected result)
    pure {t with world := h}
  | .expect n => do
    guard (returns .same (← fetch strict "doneCalls" s.world) (num n))
    pure s
  | .array xs => do
    guard (a = .record)
    let (vs,h) ← arguments strict xs s.world
    let world ← AsyncSelf.compare strict "rejectionValues" vs h
    pure {s with world}

def block (strict : Bool) (a : Handler) : List Statement → State → Option State
  | [],s => some s
  | x::xs,s => do block strict a xs (← execute strict a s x)

def resume (strict : Bool) (handler : Handler) : Reaction Label := fun (k,i) r s => do
  let t ← match k with
    | .listener => do report strict handler (← callbackArgs r) s
    | .next body => do guard (r = void); block strict handler body s
    | .finish => do guard (r = void); real strict s
  settle i void t

def chain (strict : Bool) : List (List Statement) → Nat → State → Option (Nat × State)
  | [],i,s => do
    guard (fetch strict "realDone" s.world = some (.object 43))
    attach i .finish s
  | body::rest,i,s => do
    let (j,t) ← attach i (.next body) s
    chain strict rest j t

def start (strict : Bool) (p : Program) : Option (Nat × State) := do
  let world ← prepare strict p.handler
  let (i,t) := reserve (α := Label) {world}
  let s ← block strict p.handler p.start t
  let u ← settle i void s
  chain strict p.chain i u

end JsProof.Test262.AsyncSelfDone
