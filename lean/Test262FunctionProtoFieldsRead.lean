import Test262FunctionProtoFieldsProgram
import Test262FunctionAliasLex

/-! Only complete three-argument descriptor checks with pure literal fields are admitted. Subsequent assertions use the same intrinsic receiver, with no intervening user code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProtoFields
open Objects
open Values (Datum Text)
open ThrowType (ascii)
open ThrowType (Name Side Accessors Invocation Store invoke proto)

open JsProof.Test262.Runtime (Tokens Lexeme)
abbrev lexAll := FunctionAlias.lex

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def path := [Lexeme.word "Function",.dot,.word "prototype"]

def flag : String → Option Bool
  | "false" => some false
  | "true" => some true
  | _ => none

def expected : Tokens → Option (Datum × Tokens)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | _ => none

def slot : String → Option Absent
  | "length" => some .length
  | "prototype" => some .prototype
  | "callee" => some .callee
  | _ => none

def blocked : String → Option Name
  | "caller" => some .caller
  | "arguments" => some .arguments
  | _ => none

def statement : Tokens → Option (Observation × Tokens)
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::ts => do
    let ⟨.dot,_⟩::⟨.word k,_⟩::⟨.comma,_⟩::t ← take path ts | none
    let (v,tail) ← expected t
    return (.absent (← slot k) v,← take [.rp,.semi] tail)
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::⟨.lp,_⟩::
    ⟨.word "TypeError",_⟩::⟨.comma,_⟩::⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::ts => do
    let ⟨.dot,_⟩::⟨.word k,_⟩::t ← take path ts | none
    return (.throws (← blocked k),← take [.rp,.semi] t)
  | _ => none

def more : Nat → Tokens → Option (List Observation)
  | _,[] => some []
  | n+1,ts => do
    let (r,t) ← statement ts
    return r::(← more n t)
  | _,_ => none

def boolean (keyName : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word b,_⟩::rest ← take [.comma,.word keyName,.colon] ts | none
  return (← flag b,rest)

def parse (ts : Tokens) : Option Program := do
  let t ← take ([.word "verifyProperty",.lp] ++ path ++
    [.comma,.str (ascii "length"),.comma,.lc,.word "value",.colon]) ts
  let ⟨.number v,_⟩::t := t | none
  let (w,t) ← boolean "writable" t
  let (e,t) ← boolean "enumerable" t
  let (c,t) ← boolean "configurable" t
  let t ← take [.rc,.rp,.semi] t
  guard (!t.isEmpty)
  return ⟨v,w,e,c,← more 16 t⟩

end JsProof.Test262.FunctionProtoFields
