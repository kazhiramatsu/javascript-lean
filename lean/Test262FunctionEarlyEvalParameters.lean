import Test262FunctionEarlyEvalRules

/-! Binding identifiers in this fragment are a lowercase ASCII
letter optionally followed by one digit. Parameter initializers
are numeric literals. A rest parameter must terminate the list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionEarlyEval
open Objects
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)
open Values (Text)
open Assign (bind_some_iff)
open Negative.Bindings (Definition Parameter Signature signatureOk boundNames fresh fresh_iff)

def name (s : String) :=
  match bytes s with
  | [c] => 'a' ≤ c && c ≤ 'z'
  | [c,d] => 'a' ≤ c && c ≤ 'z' && '0' ≤ d && d ≤ '9'
  | _ => false

def list : Nat → Tokens → Option (List Item × Tokens)
  | 0,_ => none
  | _+1,⟨.word "#rest",_⟩::⟨.word x,_⟩::⟨.rp,_⟩::ts => do
    guard (name x)
    return ([.rest x],ts)
  | n+1,⟨.word x,_⟩::ts => do
    guard (name x)
    let (param,more) := match ts with
      | ⟨.eq,_⟩::⟨.number _,_⟩::xs => (Item.initialized x,xs)
      | _ => (.simple x,ts)
    match more with
    | ⟨.rp,_⟩::rest => return ([param],rest)
    | ⟨.comma,_⟩::rest =>
      let (ps,xs) ← list n rest
      return (param::ps,xs)
    | _ => none
  | _,_ => none

def parameters : Tokens → Option (List Item × Tokens)
  | ⟨.lp,_⟩::⟨.rp,_⟩::ts => some ([],ts)
  | ⟨.lp,_⟩::ts => list ts.length ts
  | _ => none

def statement : Tokens → Option (Body × Tokens)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.empty,ts)
  | ⟨.lc,_⟩::⟨.word kind,_⟩::⟨.word x,_⟩::xs => do
    guard (name x)
    let (initialized,tail) := match xs with
      | ⟨.eq,_⟩::⟨.number _,_⟩::ys => (true,ys)
      | _ => (false,xs)
    let ⟨.semi,_⟩::⟨.rc,_⟩::rest := tail | none
    match kind with
    | "var" => return (.variableName x,rest)
    | "let" => return (.lexical x false,rest)
    | "const" => return (.lexical x (!initialized),rest)
    | _ => none
  | _ => none

end JsProof.Test262.FunctionEarlyEval
