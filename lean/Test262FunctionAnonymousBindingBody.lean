import Test262FunctionBodyConversion
import Test262AsyncNamedScopeCell
import Test262FunctionNewRealm

/-! Dynamic bodies consist of a single return or a return of a zero-argument
function expression. In the latter the only possible eval argument is an
empty string. The named variant tests a real lexical binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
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

inductive Code where
  | read
  | closure (binding emptyEval : Bool)
  deriving Lean.ToExpr, DecidableEq

def Code.nested : Code → Bool
  | .read => false
  | .closure .. => true

def ending (ts : Tokens) : Option Tokens := do
  let t ← take [.word "typeof",.word "anonymous"] (← tight (← take [.word "return"] ts))
  if let ⟨.semi,_⟩::u := t then return u
  return t

def body (ts : Tokens) : Option Code := do
  if let some [] := ending ts then return .read
  let t ← take [.word "function"] (← tight (← take [.word "return"] ts))
  let (self,t) := match t with
    | ⟨.word "anonymous",_⟩::u => (true,u)
    | _ => (false,t)
  let t ← take [.lp,.rp,.lc] t
  let (d,t) := match take [.word "eval",.lp,.str [],.rp,.semi] t with
    | some u => (true,u)
    | _ => (false,t)
  let t ← take [.rc] (← ending t)
  guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
  return .closure self d

def scanBody (s : Text) :=
  Runtime.Lex.scan false (s.length+1) false (s.map Char.ofNat)

def compile (s : Text) : Option Code := do
  guard (s.all fun n => decide (n < 128))
  body (← scanBody s)

def build (s : Text) : Builder := ⟨.construct,[literal (parameter s)]⟩

theorem prepared (t : Trace) (s : Text) :
    Prepared argument toText t (build s).args (.ok ⟨[],s⟩,t) :=
  .normal (all_arguments t [parameter s]) (parameters t [s])

end JsProof.Test262.FunctionAnonymousBinding
