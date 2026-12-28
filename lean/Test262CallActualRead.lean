import Test262CallInvalid
import Test262LiteralMethod
import ObjectArgumentsMap

/-!
Calls pass a list of safe non-negative integer literals. Each condition compares function length, arguments length or an array-indexed argument against a number or undefined. The body returns the arguments object directly, with no intervening line terminator or parameter writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActual
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single Collected reference)
open GeneratorMeta (num unpack repack fn ascii key)
open Objects.Arguments (size visible atIndex Binding initial_length initial_index)
open Objects.Assign (indexKey lengthKey)

abbrev V := Objects.Value
abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

inductive Source where
  | functionLength
  | actual (values : List Nat) (index : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Probe where
  source : Source
  expected : Option Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  viaVar : Bool
  pair : Bool
  probes : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.arity (p : Program) := if p.pair then 2 else 0

namespace Read
open ComputedReserved.Read (take)
open RelationOrder.Read (noLine notEqual string)

def source (t : Tokens) : Option (Source × Tokens) := do
  let t ← take [.word "f_arg"] t
  match t with
  | .standard ⟨.dot,_⟩::t => pure (.functionLength,← take [.word "length"] t)
  | _ =>
    let (actual,t) ← CallInvalid.Read.args t
    guard (decide (actual.length ≤ Objects.Arrays.maxLength))
    match t with
    | .standard ⟨.dot,_⟩::t => pure (.actual actual none,← take [.word "length"] t)
    | .standard ⟨.lb,_⟩::.standard ⟨.number i,_⟩::t =>
      guard (decide (i < Objects.Arrays.maxLength))
      pure (.actual actual (some i),← take [.rb] t)
    | _ => none

def expected : Tokens → Option (Option Nat × Tokens)
  | .standard ⟨.word "undefined",_⟩::t => some (none,t)
  | .standard ⟨.number n,_⟩::t => some (some n,t)
  | _ => none

def probe (t : Tokens) : Option (Probe × Tokens) := do
  let (left,t) ← source (← take [.word "if",.lp] t)
  let (value,t) ← expected (← notEqual t)
  let t ← take [.rp,.lc,.word "throw"] t
  noLine t
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  let (_,t) ← source (← take [.plus,.lp] t)
  pure (⟨left,value⟩,← take [.rp,.rp,.semi,.rc] t)

def probes : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← probe t
    pure (p::(← probes n t))

def separator : Tokens → Option Tokens
  | .standard ⟨.semi,_⟩::t => some t
  | .standard ⟨k,true⟩::t => some (.standard ⟨k,true⟩::t)
  | _ => none
end Read

open ComputedReserved.Read (take)

def parse (t : Tokens) : Option Program := do
  let (viaVar,t) ← match t with
    | .standard ⟨.word "var",_⟩::t => do
      pure (true,← take [.word "f_arg",.eq,.word "function",.lp] t)
    | _ => do pure (false,← take [.word "function",.word "f_arg",.lp] t)
  let (pair,t) ← match t with
    | .standard ⟨.rp,_⟩::t => some (false,t)
    | _ => do pure (true,← take [.word "x",.comma,.word "y",.rp] t)
  let t ← take [.lc,.word "return"] t
  RelationOrder.Read.noLine t
  let t ← take [.word "arguments",.semi,.rc] t
  let t ← if viaVar then Read.separator t else some t
  guard (!t.isEmpty)
  pure ⟨viaVar,pair,← Read.probes t.length t⟩

end JsProof.Test262.CallActual
