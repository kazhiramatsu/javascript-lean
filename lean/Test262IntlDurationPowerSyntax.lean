import Test262IntlDurationPowerLex
import ObjectIntlDurationRecord

/-!
The outer loop binds exactly one calendar field and each inner loop creates two independent bags. Bind the labels to their actual sign, assertion and field. No extra statement is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Options (ascii)
open PromiseMethod (take Reader)

inductive Expr where
  | pow | above | below | safe | maximum
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  units : List Axis
  invalid : List Expr
  valid : List Expr
  deriving Repr, Lean.ToExpr

namespace Read
def array (reader : Reader α) : Nat → Reader (List α)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← reader ts
    let (xs,t) ← array reader fuel (← take [.comma] t)
    return (x::xs,t)

def expr : Reader Expr := fun ts => do
  if let some t := take [.word "Number",.dot] ts then
    if let some t := take [.word "MAX_VALUE"] t then return (.maximum,t)
    return (.safe,← take [.word "MAX_SAFE_INTEGER"] t)
  let t ← take [.number 2,.word "#power",.number 32] ts
  if let some u := take [.plus,.number 1] t then return (.above,u)
  if let some u := take [.minus,.number 1] t then return (.below,u)
  return (.pow,t)

def calendar : Reader Axis
  | ⟨.str s,_⟩::t => do
    let k ← [Axis.years,.months,.weeks].find? (fun k => decide (s = ascii k.name))
    return (k,t)
  | _ => none

end Read
end JsProof.Test262.IntlDurationPower
