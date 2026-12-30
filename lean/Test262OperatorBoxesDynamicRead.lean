import Test262OperatorBoxesDynamicLaws

/-!
All checked operands and their diagnostic expressions use closed calls. In particular every Function request must have exactly zero arguments with both parentheses present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxesDynamic
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V)
open Dates.CallNow (Reading)
open Test262.DynamicFunction (Host Builder Trace)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start textToken booleanToken)

abbrev lex := OperatorBoxes.lex
namespace Read

def request (ts : Tokens) : Option (Request × Tokens) := do
  let t ← take [.word "new"] ts
  match t with
  | ⟨.word "Object",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::u => pure (.builtin .object none,u)
  | ⟨.word "Function",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::u => pure (.function,u)
  | ⟨.word "Array",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::u => pure (.array,u)
  | ⟨.word "Date",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::u => pure (.date false,u)
  | ⟨.word "Date",_⟩::⟨.lp,_⟩::⟨.number 0,_⟩::⟨.rp,_⟩::u => pure (.date true,u)
  | ⟨.word "String",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::u => pure (.builtin .string none,u)
  | ⟨.word "String",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::u =>
    pure (.builtin .string (some (.primitive (.text s))),u)
  | ⟨.word "Boolean",_⟩::⟨.lp,_⟩::t =>
    let (v,u) ← OperatorBoxes.Read.single t
    pure (.builtin .boolean v,u)
  | ⟨.word "Number",_⟩::⟨.lp,_⟩::t =>
    let (v,u) ← OperatorBoxes.Read.single t
    pure (.builtin .number v,u)
  | _ => none

def operand (ts : Tokens) : Option (Request × Tokens) := do
  let (r,t) ← request (← take [.bang,.lp] ts)
  pure (r,← take [.rp] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (req,t) ← operand (← take [.word "if",.lp] ts)
  let (v,t) ← booleanToken (← take [.word "!=="] t)
  let t ← start "throw" (← take [.rp,.lc] t)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let (_,t) ← operand (← take [.plus,.lp] t)
  pure (⟨req,v⟩,← take [.rp,.rp,.semi,.rc] t)

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    pure (r :: (← more n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← Read.row ts
  pure (first :: (← Read.more 22 t))

end JsProof.Test262.OperatorBoxesDynamic
