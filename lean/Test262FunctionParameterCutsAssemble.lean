import Test262FunctionParameterCutsSpread

/-! The helper uses a rest array and slice(0,-1). With exactly two inputs its join never emits the separator. CreateDynamicFunction performs all conversions but keeps the final string separate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

structure Pair where
  param : Text
  body : Text
  deriving Lean.ToExpr

def args (p : Pair) := [p.param,p.body]
def introText := ascii "function anonymous("
def middle := ascii ") {" ++ [10]
def ending : Text := [10,125]

def atIndex : List Text → Nat → Text
  | [],_ => []
  | x::_,0 => x
  | _::xs,i+1 => atIndex xs i

def assemble (p : Pair) : Text :=
  introText ++ List.intercalate (ascii ", ") ((args p).take ((args p).length-1)) ++
    middle ++ atIndex (args p) ((args p).length-1) ++ ending

def dumped (p : Pair) : Text :=
  introText ++ p.param ++ middle ++ p.body ++ ending

theorem assembled (p : Pair) : assemble p = dumped p := by
  change introText ++ (p.param ++ []) ++ middle ++ p.body ++ ending = dumped p
  rw [List.append_nil]
  rfl

def builder (p : Pair) : Builder :=
  ⟨.construct,((args p).map parameter).map literal⟩

theorem prepared (p : Pair) (t : Trace) :
    Prepared argument toText t (builder p).args (.ok ⟨p.param,p.body⟩,t) := by
  have ordered : Prepared argument toText t (builder p).args
      (.ok (Objects.DynamicFunction.separate (args p)),t) :=
    .normal (all_arguments t ((args p).map parameter)) (parameters t (args p))
  change Prepared _ _ _ _ (.ok ⟨p.param ++ [],p.body⟩,t) at ordered
  rw [List.append_nil] at ordered
  exact ordered

def bodyText (p : Pair) := [10] ++ p.body ++ [10]

end JsProof.Test262.FunctionParameterCuts
