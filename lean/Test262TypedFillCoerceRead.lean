import Test262TypedSetOffsetRead
import Test262TypedSetOffsetCoerce
import ObjectTypedRangePrepare

/-!
Each successful fill resets sample. Several throwing fills can target
the same sample without intervening initialization. An expected value
is parsed with its original Number or BigInt type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFillCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedSetOffset (Arg Trace argument)
open TypedSetGate (isBig)
open TypedArrays.Ranges (Request Plan Ops Runs prepare)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSetOffset.lexAll

inductive Claim where
  | same (value : Datum)
  | wrongType
  | invalidSyntax
  deriving Repr, Lean.ToExpr

structure Call where
  value : Arg
  claim : Claim
  deriving Repr, Lean.ToExpr

inductive Step where
  | reset (cell : Datum)
  | invoke (call : Call)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Family
  steps : List Step
  deriving Repr, Lean.ToExpr

namespace Read

def method : Reader Arg := fun t => do
  let (x,t) ← argument (← take [.word "sample",.dot,.word "fill",.lp] t)
  return (x,← take [.rp,.semi] t)

def step : Reader Step := fun t => do
  if let some t := take [.word "sample",.eq] t then
    let ([x],t) ← TypedSetOffset.Read.create t | none
    return (.reset x,t)
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (name,t) ← KeyedTable.Read.word t
    let err ← match name with
      | "TypeError" => some Claim.wrongType
      | "SyntaxError" => some .invalidSyntax
      | _ => none
    let t ← take [.comma,.word "function",.lp,.rp,.lc] t
    let (x,t) ← method t
    return (.invoke ⟨x,err⟩,← finish (← take [.rc] t))
  let (x,t) ← method t
  let t ← take [.word "sample",.lb,.decimal 0,.rb,.comma] (← take same t)
  let (expected,t) ← TypedSetOffset.Read.cell t
  return (.invoke ⟨x,.same expected⟩,← finish t)

def steps : Nat → Tokens → Option (List Step)
  | 0,_ => none
  | n+1,t => do
    if let some (_,[]) := TypedSetOffset.Read.endOf t then return []
    let (s,t) ← step t
    return s :: (← steps n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (k,t) ← family ts
  let t ← take [.word "var",.word "sample",.semi] t
  return ⟨k,← Read.steps 32 t⟩
end JsProof.Test262.TypedFillCoerce
