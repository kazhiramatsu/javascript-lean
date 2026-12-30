import Test262DateJSONSequenceProgram
import Test262FunctionAliasChunk

/-! The reader carries the line flag through comments and preserves both kinds of literal delimiter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)
open JsProof.Test262.Runtime (Tokens Lexeme)

abbrev lexAll := FunctionAlias.lex
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def noLine : Tokens → Option Tokens
  | rest@(⟨_,false⟩::_) => some rest
  | _ => none

def boolean : Reader Bool
  | ⟨.word "false",_⟩::t => some (false,t)
  | ⟨.word "true",_⟩::t => some (true,t)
  | _ => none

def whole : Reader Nat
  | ⟨.number n,_⟩::t => if n ≤ 9007199254740991 then some (n,t) else none
  | _ => none

def string : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def atom : Reader Datum
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "NaN",_⟩::t => some (.number .nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.number .posInfinity,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.number .negInfinity,t)
  | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word "PI",_⟩::t => some (pi,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ts => do
    if let some (b,t) := boolean ts then return (.flag b,t)
    let (n,t) ← whole ts
    return (.number (.ofNat n),t)

def field : Reader Field
  | ⟨.word "valueOf",_⟩::t => some (.value,t)
  | ⟨.word "toString",_⟩::t => some (.string,t)
  | ⟨.word "toISOString",_⟩::t => some (.iso,t)
  | _ => none

def result : Reader Return
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.object,t)
  | ⟨.lb,_⟩::⟨.rb,_⟩::t => some (.array,t)
  | ts => do
    let (v,t) ← atom ts
    return (.primitive v,t)

def returnsToken (ts : Tokens) : Option Tokens := do
  noLine (← take [.word "return"] ts)

def readFn (ts : Tokens) : Option (Bool × Return × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] ts
  let write := take [.word "called",.eq,.word "true",.semi] t
  let (v,t) ← result (← returnsToken (write.getD t))
  return (write.isSome,v,← take [.semi,.rc] t)

def sameValue := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def endAssert := [Lexeme.rp,.semi]

def assertion (ts : Tokens) (check : List Lexeme) : Option Tokens :=
  take (sameValue ++ check ++ endAssert) ts

def nested (t : Tokens) : Option (Code × Tokens) := do
  let head := assertion t [.word "called",.comma,.word "true"]
  let checked ← match head with
    | none => some t
    | some tail => take [.word "asserted",.eq,.word "true",.semi] tail
  let (false,.primitive x,tail) ← readFn (← returnsToken checked) | none
  return (.supplies head.isSome x,tail)

def body : Reader Code
  | ⟨.word "throw",_⟩::ts => do
    let t ← noLine ts
    if let some u := take [.word "new",.word "Error",.lp] t then
      let (s,k) ← string u
      return (.bomb s,← take [.rp] k)
    let (n,k) ← whole t
    return (.raises n,k)
  | ts => nested ts

end JsProof.Test262.DateJSONSequence
