import Test262FunctionAnonymousBinding
import Test262FunctionMemberOrigin
import Test262ScopeEvalInstantiation
import Test262AsyncNamedScopeCell
import ObjectForInWalk
import Test262ArgumentIteratorFramesList
import Test262BindingIterator

/-! Six empty-body function and class forms. An explicit name is
obtained only from the binding identifier, never from a test flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

inductive Flavor where
  | regular | generator | asyncFn | arrow | asyncArrow | classValue
  deriving DecidableEq, Repr, Lean.ToExpr

def Flavor.kind : Flavor → FunctionMetadata.Kind
  | .regular | .asyncFn => .regular
  | .generator => .generator
  | .arrow | .asyncArrow => .arrow
  | .classValue => .classValue

structure Form where
  flavor : Flavor
  label : Option String
  deriving DecidableEq, Repr, Lean.ToExpr

def Form.metadata (f : Form) : FunctionMetadata.FunctionValue :=
  ⟨f.flavor.kind,f.label,[],true⟩

def name? : Tokens → Option String × Tokens
  | ⟨.word "named",_⟩::t => (some "named",t)
  | ⟨.word "alias",_⟩::t => (some "alias",t)
  | t => (none,t)

def functionForm (k : Flavor) (t : Tokens) : Option (Form × Tokens) := do
  let (name,t) := name? t
  return (⟨k,name⟩,← take [.lp,.rp,.lc,.rc] t)

def arrowForm (k : Flavor) (t : Tokens) : Option (Form × Tokens) := do
  let u ← tight (← take [.lp,.rp] t)
  return (⟨k,none⟩,← take [.arrow,.lc,.rc] u)

def form (t : Tokens) : Option (Form × Tokens) := do
  if let some t := take [.word "function"] t then
    if let some t := take [.star] t then return ← functionForm .generator t
    return ← functionForm .regular t
  if let some t := take [.word "async"] t then
    let t ← tight t
    if let some t := take [.word "function"] t then return ← functionForm .asyncFn t
    return ← arrowForm .asyncArrow t
  if let some t := take [.word "class"] t then
    let (name,t) := name? t
    return (⟨.classValue,name⟩,← take [.lc,.rc] t)
  arrowForm .arrow t

def compile (s : Text) : Option Form := do
  guard (s.length ≤ 128 && s.all (fun u => decide (32 ≤ u ∧ u < 127 ∧ u ≠ 47)))
  let (f,[]) ← form (← scanBody s) | none
  return f

end JsProof.Test262.FunctionNameFor
