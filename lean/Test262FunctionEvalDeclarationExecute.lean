import Test262FunctionEvalDeclarationBinding

/-! The generated body stays sloppy under either Script caller. The two host permissions refer to the exact generated strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

structure Site where
  source : Text
  call : Bool
  expected : Datum
  deriving Lean.ToExpr

def compile (x : Site) : Option Inner := do
  compileEval (← body x.source)

def Permits (g : Gate) (x : Site) : Prop :=
  g.dynamic ⟨[],x.source⟩ = true ∧ ∀ s, body x.source = some s → g.direct s = true

inductive Evaluates (g : Gate) (ambient : Env) (h : Store) (x : Site) :
    Datum → Store → Prop where
  | dynamic :
      (∀ t, Prepared argument toText t (build x.source).args (.ok ⟨[],x.source⟩,t)) →
      g.dynamic ⟨[],x.source⟩ = true → body x.source = some s →
      Fresh h "anonymous" outer t →
      g.direct s = true → Parsed s q → InvokeInner ambient t q x.call v u →
      Evaluates g ambient h x v u

def nextState (h : Store) := innerHeap (FunctionNew.ordinary h "anonymous" 0).2

theorem evaluated {x q} {g : Gate} (allowed : Permits g x) (ambient h)
    (ok : compile x = some q) (calls : x.call = q.closure) :
    Evaluates g ambient h x q.value (nextState h q) := by
  obtain ⟨s,parsed,decoded⟩ := Assign.bind_some_iff.mp ok
  refine .dynamic (fun t => prepared t _) allowed.1 parsed (fresh ..)
    (allowed.2 _ parsed) (lexical decoded) ?_
  rw [calls]
  exact invoked ..

end JsProof.Test262.FunctionEvalDeclaration
