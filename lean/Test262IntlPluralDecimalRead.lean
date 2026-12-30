import Test262IntlDateFractionSyntax
import ObjectIntlPluralDecimal

/-!
Keep both decimal token spellings and require their corresponding string tokens separately. The declarations, options, method calls, integer controls, statements and assertion labels are checked in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralDecimal
open Values Objects


open Intl.PluralDecimal (Direction)
open IntlDateFraction (take extra)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

def input : Direction → String
  | .ceil => "1.0000000000000001"
  | .floor => "0.99999999999999999"

def control : Direction → Nat
  | .ceil => 2
  | .floor => 0

def variableName : Direction → String
  | .ceil => "plCeil"
  | .floor => "plFloor"

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (part,tail) ← (if c = '1' then extra (input .ceil) (c::cs)
      else if c = '0' then extra (input .floor) (c::cs) else none) <|> Runtime.Lex.read false line c cs
    let ts ← scan fuel part.after tail
    return part.emit line ts

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported plural decimal token"

def message (d : Direction) (text : Bool) :=
  let up := if text then d == .ceil else d == .floor
  input d ++ " as a " ++ (if text then "String" else "Number") ++
    " rounds " ++ (if up then "up" else "down") ++ " to " ++ toString (if text then control d else 1)

def constructor (d : Direction) : Words :=
  [.word "const",.word (variableName d),.eq,.word "new",.word "Intl",.dot,.word "PluralRules",
    .lp,.str (ascii "en"),.comma,.lc,.word "roundingMode",.colon,.str (ascii d.name),.comma,
    .word "maximumFractionDigits",.colon,.number 0,.comma,.rc,.rp,.semi]

def call (d : Direction) (a : Runtime.Lexeme) : Words :=
  [.word (variableName d),.dot,.word "select",.lp,a,.rp]

def compare (d : Direction) (text : Bool) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp] ++
    call d (if text then .str (ascii (input d)) else .word (input d)) ++ [.comma] ++
    call d (.number (if text then control d else 1)) ++
    [.comma,.str (ascii (message d text)),.rp,.semi]

def group (d : Direction) := constructor d ++ compare d false ++ compare d true
abbrev Program := List Direction

def parse (ts : Tokens) : Option Program := do
  let t ← take (group .ceil) ts
  let [] ← take (group .floor) t | none
  return [.ceil,.floor]
end JsProof.Test262.IntlPluralDecimal
