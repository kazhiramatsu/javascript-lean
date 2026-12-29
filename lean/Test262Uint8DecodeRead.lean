import Test262Uint8DecodeTables

/-!
Consume the complete body. Only the target snapshot production admits reassignment, and only after a preceding declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Decode
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read
open Uint8Encode (Options)
open Uint8Encode.Read (trailing)
namespace Read

def direct : Parser (Probe Request)
  | ts@(_::_::⟨.word "throws",_⟩::_) => reject ts
  | ts@(⟨.word "var",_⟩::_) => destination ts
  | ts => factoryCase ts

def rows : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | _+1,ts@(⟨.word "var",_⟩::⟨.word "illegal",_⟩::_) => illegal ts
  | n+1,ts => do
    let (x,tail) ← direct ts
    return x :: (← rows n tail)

def entire (parse : Parser A) (ts : Tokens) : Option A := do
  let (result,[]) ← parse ts | none
  return result

end Read

def parse : Tokens → Option Program
  | [] => none
  | ts@(_::⟨.word "standardBase64Vectors",_⟩::_) => Read.entire Read.table ts
  | ts@(_::⟨.word "whitespaceKinds",_⟩::_) => Read.entire Read.whitespace ts
  | ts@(_::⟨.word "base",_⟩::_) => do
    let sub ← Read.entire Read.subarray ts
    return [sub]
  | ts => Read.rows (ts.length+1) ts <|> Read.snapshots (ts.length+1) true ts

def lex := Uint8Guard.lex

end JsProof.Test262.Uint8Decode
