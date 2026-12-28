import Test262ForOfProtocol
import ObjectToDescriptor

/-!
ECMA-262 edition 16 §§14.7.4.2–4. The init, per-iteration
environment, test, body and increment can all affect the state.
Empty and undefined are distinct even across break and continue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)

/-- Each expression can throw after mutating the store. -/
abbrev Action (S A : Type) := S → Except Fault A × S

/-- The `copy` action creates the per-iteration lexical environment.
Use `skip` for var, const and expression heads, and for any absent
initializer or increment. An absent test uses `always`. -/
structure Loop (S : Type) where
  init : Action S Unit
  copy : Action S Unit
  test : Action S Objects.Value
  body : S → Exit × S
  increment : Action S Unit

inductive Phase where
  | init | copy | test | body | increment
  deriving Repr, DecidableEq

structure Final (S : Type) where
  phase : Phase
  exit : Exit
  state : S
  deriving DecidableEq

inductive Next (S : Type) where
  | done (result : Final S)
  | more (prior : Scalar) (state : S)
  deriving DecidableEq

variable {S : Type}

def skip : Action S Unit := fun s => (.ok (),s)
def always : Action S Objects.Value := fun s => (.ok (.primitive (.flag true)),s)

/-- The owner of an unlabelled break discharges it after the body
algorithm. It keeps all mutations, including those before an exception. -/
def Final.statement (r : Final S) : Exit × S := (r.exit.finish,r.state)

def Loop.clone (m : Loop S) (s : S) : Next S :=
  match m.copy s with
  | (.error x,t) => .done ⟨.copy,.raised x,t⟩
  | (.ok (),t) => .more .undef t

def Loop.enter (m : Loop S) (s : S) : Next S :=
  match m.init s with
  | (.error x,t) => .done ⟨.init,.raised x,t⟩
  | (.ok (),t) => m.clone t

def Loop.advance (m : Loop S) (prior : Scalar) (s : S) : Next S :=
  match m.copy s with
  | (.error x,t) => .done ⟨.copy,.raised x,t⟩
  | (.ok (),t) =>
    match m.increment t with
    | (.error x,u) => .done ⟨.increment,.raised x,u⟩
    | (.ok (),u) => .more prior u

def Loop.after (m : Loop S) (labels : List String) (prior : Scalar)
    (e : Exit) (s : S) : Next S :=
  if e.continues labels then m.advance (e.carried prior) s
  else .done ⟨.body,e.fill (some prior),s⟩

def Loop.step (m : Loop S) (labels : List String) (prior : Scalar) (s : S) : Next S :=
  match m.test s with
  | (.error x,t) => .done ⟨.test,.raised x,t⟩
  | (.ok v,t) =>
    if truthy v then
      let (e,u) := m.body t
      m.after labels prior e u
    else .done ⟨.test,.normal (some prior),t⟩

/-- One budget unit authorizes one head test, including the final
failed test. A failed initialization has cost zero. -/
def execute (m : Loop S) (labels : List String) : Nat → Next S → Option (Final S)
  | _,.done r => some r
  | 0,.more _ _ => none
  | n+1,.more v s => execute m labels n (m.step labels v s)

def run (m : Loop S) (labels : List String) (budget : Nat) (s : S) :=
  execute m labels budget (m.enter s)

end JsProof.Test262.ClassicFor
