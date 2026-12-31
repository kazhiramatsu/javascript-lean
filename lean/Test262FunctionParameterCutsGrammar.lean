import Test262FunctionParameterCutsAssemble

/-! Parse a positive subset of complete Script declarations independently. Function bodies are empty or a single var with an empty function expression. A default may contain a no-substitution template or an empty anonymous function. -/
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

inductive Parameter where
  | empty
  | template (name : String) (text : Text)
  | closure (name : String)
  deriving Lean.ToExpr

inductive Statements where
  | empty
  | variableInit (name : String)
  deriving Lean.ToExpr

structure Decl where
  param : Parameter
  statements : Statements
  deriving Lean.ToExpr

def identifier := FunctionEarlyEval.name
def emptyFn : List Lexeme := [.word "function",.lp,.rp,.lc,.rc]

def formal : Tokens → Option (Parameter × Tokens)
  | ⟨.rp,_⟩::t => some (.empty,t)
  | ⟨.word x,_⟩::⟨.eq,_⟩::t => do
    guard (identifier x)
    if let ⟨.str s,_⟩::⟨.rp,_⟩::t := t then return (.template x s,t)
    let t ← take [.rp] (← take emptyFn t)
    return (.closure x,t)
  | _ => none

def declarations : Tokens → Option Statements
  | [⟨.rc,_⟩] => some .empty
  | ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::t => do
    guard (identifier x)
    let t ← take emptyFn t
    let t := match t with | ⟨.semi,_⟩::u => u | _ => t
    let [] ← take [.rc] t | none
    return .variableInit x
  | _ => none

def declaration (ts : Tokens) : Option Decl := do
  let (p,t) ← formal (← take [.word "function",.word "anonymous",.lp] ts)
  return ⟨p,← declarations (← take [.lc] t)⟩

def complete (p : Pair) : Option Decl := do
  declaration (← FunctionEarlyEval.nested (dumped p))

def allowedUnit (n : Nat) : Bool :=
  decide (32 ≤ n ∧ n < 127 ∧ n ≠ 34 ∧ n ≠ 39 ∧ n ≠ 36 ∧ n ≠ 92)

def simple (s : Text) := decide (s.length ≤ 64) && s.all allowedUnit

end JsProof.Test262.FunctionParameterCuts
