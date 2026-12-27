import ObjectUpdateOrder
import Test262Compound

/-!
Script scanner for updates. The postfix restriction and the line
terminator following throw are checked by the parser. Character
escapes are only admitted inside strings. Hexadecimal BigInt
magnitudes are accumulated as naturals, without a float detour.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
namespace Scanner

def hex (value : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | 'n'::tail => do
    guard (!tail.head?.any idPart)
    return (value,tail)
  | c::cs => do
    let d ← NumericText.digit 16 c.toNat
    hex (16*value+d) cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if let ('-','-'::rest) := (c,cs) then
      guard (rest.head? != some '>')
      return ⟨.word "--",line⟩ :: (← scan fuel false rest)
    if let ('!','='::'='::rest) := (c,cs) then
      return ⟨.word "!==",line⟩ :: (← scan fuel false rest)
    if let ('0',x::d::ds) := (c,cs) then
      if x == 'x' || x == 'X' then
        let initial ← NumericText.digit 16 d.toNat
        let (value,rest) ← hex initial ds
        return ⟨.word "#big",line⟩ :: ⟨.number value,false⟩ :: (← scan fuel false rest)
    if digit c then
      let (tokens,tail) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan fuel false tail)
    if c.toNat == 194 then
      let d::rest := cs | none
      guard (d.toNat == 160)
      return ← scan fuel line rest
    let (part,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel part.after tail
    return part.emit line more
end Scanner

def lexAll (s : String) : Result Tokens :=
  match Scanner.scan (s.utf8ByteSize + 1) false (bytes s) with
  | none => reject "syntax" "unsupported update token"
  | some t => .ok t
end JsProof.Test262.Update
