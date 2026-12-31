import Test262FunctionEarlyEvalLex
import Test262AsyncActivationFrame
import ObjectCompoundEnv
import Test262ScopeEvalInstantiation
import Test262FunctionAnonymousBinding

/-! Direct sloppy eval in a non-simple formal initializer. Its fresh lexical
frame and the parameter record lie above the function variable record.
Project the reachable heap onto g and @@unscopables. No evaluated
operation observes the prototypes' other properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

inductive ObjectPlan where
  | empty
  | shadow
  | masked (block : Bool)
  deriving Lean.ToExpr

structure Body where
  strict : Bool
  obj : ObjectPlan
  compare : Bool
  deriving Lean.ToExpr

def interval : ScopeEval.Interval := [[],["a","arguments"]]

theorem declared : ScopeEval.Instantiated false interval "g" .caller :=
  ScopeEval.instantiated false interval "g"

theorem clash : ScopeEval.Instantiated false interval "a" .syntaxError :=
  ScopeEval.instantiated false interval "a"

def base : Store := ⟨[{}, {prototype := some 0}, {prototype := some 0}],()⟩
def globalId : ObjectId := 2
def closure := FunctionNew.ordinary base "g" 0
def fn := closure.1
def withId := closure.2.nodes.length

def entry (k : Key) (v : V) : Key × Descriptor := (k,.data v true true true)
def literal (content : List (Key × Descriptor)) : Object :=
  {prototype := some 0, properties := content}

def heap : ObjectPlan → Store
  | .empty => (closure.2.allocate (literal [])).2
  | .shadow => (closure.2.allocate (literal [entry (key "g") (.object fn)])).2
  | .masked b =>
    let fields := [entry (key "g") (.object fn),entry (.symbol 0) (.object (withId+1))]
    let h := (closure.2.allocate (literal fields)).2
    (h.allocate (literal [entry (key "g") (flag b)])).2

def env : Context Unit :=
  { name := ascii "g", strict := false, unscopables := 0
    calls := fun _ _ _ h => (.typeError,h)
    load := fun _ i => if i = 2 then some (.object fn) else none
    store := fun _ _ _ => none
    referenceError := fun h => (.undef,h) }

def chain : List Record :=
  [.object withId true,.frame 0,.frame 1,.frame 2,.object globalId false]

theorem installed (plan : ObjectPlan) :
    (heap plan).node fn = some (FunctionNew.ordinaryFunction "g" 0 base.nodes.length) := by
  cases plan <;> rfl

end JsProof.Test262.FunctionEvalWithParam
