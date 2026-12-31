import Test262FunctionEvalWithParam

/-! Ordinary callees and the with object are distinct allocations. Retain
the slots consulted by the captured call and standard prototype roots.
Frame ids and heap ids inhabit separate spaces. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

inductive Site where
  | parameter (f : Bool)
  | property
  deriving Lean.ToExpr

def Site.key : Site → String
  | .parameter false => "g"
  | _ => "f"

def target := FunctionNew.ordinary base "strictThis" 0
def objId := target.2.nodes.length

def setup : Site → Store
  | .parameter _ => target.2
  | .property => (target.2.allocate (literal [entry (key "f") (.object target.1)])).2

def label : Site → String
  | .parameter _ => "h"
  | .property => "g"

def capture (s : Site) := FunctionNew.ordinary (setup s) (label s) 0
def mem (s : Site) := (capture s).2

theorem target_survives (s : Site) :
    (mem s).node target.1 = some (FunctionNew.ordinaryFunction "strictThis" 0 base.nodes.length) := by
  apply (FunctionNew.pair (setup s) (label s) 0).2.2.2.2.2.1
  cases s <;> rfl

theorem fresh (s : Site) :
    FunctionAnonymousBinding.Fresh (setup s) (label s) (capture s).1 (mem s) :=
  FunctionAnonymousBinding.fresh _ _

theorem distinct (s : Site) : target.1 ≠ (capture s).1 := by
  intro eq
  have hit : (setup s).node target.1 = some (FunctionNew.ordinaryFunction "strictThis" 0 base.nodes.length) := by
    cases s <;> rfl
  rw [eq,(fresh s).2.1] at hit
  cases hit

def ctx (s : Site) : Context Unit :=
  {FunctionEvalWithParam.env with
    name := ascii s.key
    load := match s with
      | .parameter _ => fun _ i => if i = 1 then some (.object target.1) else none
      | .property => fun _ _ => none }

def captured (s : Site) (outside : List Record) : List Record :=
  match s with
  | .parameter _ => .frame 1 :: outside
  | .property => .frame 1 :: .object objId true :: outside

def start (s : Site) (outside : List Record) := Record.frame 0 :: captured s outside

def owner : Site → Record
  | .parameter _ => .frame 1
  | .property => .object objId true

end JsProof.Test262.FunctionCapturedThis
