import Test262MathScalarCall
import Test262MathScalarLex

/-!
A nonempty list of up to 64 complete scalar comparisons. Both arguments of imul are mandatory. Only literal diagnostic messages are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathScalar
open JsProof.Values
open Compound.ArithmeticNumber (unsigned signed truncate)
open MathExact (imul)

open MathNaN.Read (take scalar assertion Reader)

def method : Reader Call
  | ⟨.raw (.word "abs"),_⟩::⟨.raw .lp,_⟩::t => do
    let (x,t) ← scalar t
    return (.abs x,t)
  | ⟨.raw (.word "trunc"),_⟩::⟨.raw .lp,_⟩::t => do
    let (x,t) ← scalar t
    return (.trunc x,t)
  | ⟨.raw (.word "imul"),_⟩::⟨.raw .lp,_⟩::t => do
    let (x,t) ← scalar t
    let (y,t) ← scalar (← take [.comma] t)
    return (.imul x y,t)
  | _ => none

def statement (ts : Tokens) : Option (Assertion × Tokens) := do
  let (op,t) ← method (← take (assertion ++ [.word "Math",.dot]) ts)
  let (rhs,t) ← scalar (← take [.rp,.comma] t)
  let r := match t with
    | ⟨.raw .comma,_⟩::⟨.raw (.str _),_⟩::t => t
    | _ => t
  let tail ← take [.rp,.semi] r
  return (⟨op,rhs⟩,tail)

def statements : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | f+1,t@(_::_) => do
    let (op,rest) ← statement t
    return op :: (← statements f rest)

def parse (ts : Tokens) : Option Program := statements 65 ts

def approved (p : Program) := !p.isEmpty && check p

def Runs (p : Program) : Prop := p.isEmpty = false ∧ Checked p

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Runs,Bool.and_eq_true,check_iff]
  cases p.isEmpty <;> simp

end JsProof.Test262.MathScalar
