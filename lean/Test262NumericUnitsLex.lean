import Test262NumericUnitsRun

/-!
Four hex digits must be valid base-16 input and contiguous. Only recognized operators and signed-off operand forms are consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open BufferSlots.Read (take finish)

namespace Read
abbrev Words := List Lexeme
abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'0'::'x'::a::b::c::d::xs => do
      guard (!xs.head?.any idPart)
      let x ← NumericText.digit 16 a.toNat
      let y ← NumericText.digit 16 b.toNat
      let z ← NumericText.digit 16 c.toNat
      let w ← NumericText.digit 16 d.toNat
      let value := ((x*16+y)*16+z)*16+w
      return ⟨.number value,line⟩ :: (← scan n false xs)
  | n+1,line,'!'::'='::'='::xs => do return ⟨.word "!==",line⟩ :: (← scan n false xs)
  | n+1,line,'<'::'='::xs => do return ⟨.word "<=",line⟩ :: (← scan n false xs)
  | n+1,line,'<'::xs => do return ⟨.word "<",line⟩ :: (← scan n false xs)
  | n+1,line,'>'::'='::xs => do return ⟨.word ">=",line⟩ :: (← scan n false xs)
  | n+1,line,'>'::xs => do return ⟨.word ">",line⟩ :: (← scan n false xs)
  | n+1,line,'|'::'|'::xs => do return ⟨.word "||",line⟩ :: (← scan n false xs)
  | n+1,line,'%'::xs => do return ⟨.word "%",line⟩ :: (← scan n false xs)
  | n+1,line,x::xs => do
      let (p,tail) ← Runtime.Lex.read false line x xs
      let rem ← scan n p.after tail
      return p.emit line rem


def prefixTokens : Words :=
  [.word "var",.word "errorCount",.eq,.number 0,.semi,
   .word "var",.word "count",.eq,.number 0,.semi,
   .word "var",.word "indexP",.semi,
   .word "var",.word "indexO",.eq,.number 0,.semi,
   .word "for",.lp,.word "var",.word "index",.eq,.number 0,.semi,.word "index",
   .word "<=",.number 65535,.semi,.word "index"]

def compare (cmp : String) (n : Nat) : Words := [.lp,.word "index",.word cmp,.number n,.rp]
def guardTokens (k : Kind) : Words :=
  [.word "if",.lp] ++ compare "<" 48 ++ [.word "||"] ++ compare ">" 57 ++
    (match k with
    | .floating => []
    | .integer => [.both] ++ compare "<" 65 ++ [.word "||"] ++ compare ">" 90 ++
        [.both] ++ compare "<" 97 ++ [.word "||"] ++ compare ">" 122) ++ [.rp,.lc]

def invoke (k : Kind) : Words :=
  [.word "if",.lp] ++
  (match k with
   | .floating => [.word "parseFloat",.lp,.str [48,46,49,101,49]]
   | .integer => [.word "parseInt",.lp,.str [49,90]]) ++
  [.plus,.word "String",.dot,.word "fromCharCode",.lp,.word "index",.rp] ++
  (match k with
   | .floating => [.rp,.word "!==",.number 1]
   | .integer => [.comma,.number 36,.rp,.word "!==",.number 71]) ++ [.rp,.lc]

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "numeric-units" "unsupported token"

end JsProof.Test262.NumericUnits
