import Test262TypedArrayConversionSyntax

/-! Read all three copy arrangements for the four-byte SharedArrayBuffer
case. The source view, target view and both fresh buffers have separate
bindings. Only the integer targets that survive the two guards are
reachable. The optional Float16 binding is tested before use. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayConversion

namespace Parser
open TypedArrayBrands (Reader Tokens)

def excludeCtor (ctor tag : String) : Tokens → Option Tokens
  | .word name :: .equal true false :: .word other :: tail =>
    if name == ctor && other == tag then some tail else none
  | _ => none

def integers (c : Context) : Tokens → Option Tokens
  | .word "if" :: .lp :: xs => do
    let .logical .orOp :: xs ← excludeCtor c.ctor "Float64Array" xs | none
    let .logical .orOp :: .lp :: .word "typeof" :: .word "Float16Array" ::
      .equal true true :: .text absent :: .logical .andOp :: xs ←
      excludeCtor c.ctor "Float32Array" xs | none
    guard (decide (absent = Assignments.ascii "undefined"))
    let .rp :: .logical .orOp :: xs ← excludeCtor c.ctor "Float16Array" xs | none
    let .rp :: .lc :: .word "return" :: .semi :: .rc :: .word "if" :: .lp :: xs ←
      excludeCtor c.ctor "Uint8ClampedArray" xs | none
    let .rp :: .lc :: .word "return" :: .semi :: .rc :: tail ←
      excludeCtor c.ctor "Int32Array" xs | none
    return tail
  | _ => none

def buffer : Reader String
  | .word name :: .gt :: .word "new" :: .word "SharedArrayBuffer" :: .lp ::
    .decimal 4 :: .rp :: .semi :: tail => some (name,tail)
  | _ => none

def assignList (target ctor x : String) : Tokens → Option Tokens
  | .word name :: .gt :: .word "new" :: .word k :: .lp ::
    .lb :: .word value :: .rb :: .rp :: .semi :: tail =>
    if name == target && k == ctor && value == x then some tail else none
  | _ => none

def assign (target ctor base value : String) : Tokens → Option Tokens
  | .word name :: .gt :: .word "new" :: .word k :: .lp :: .word b ::
    .rp :: .semi :: tail => do
    guard (name == target && k == ctor && b == base)
    indexWrite target value tail
  | _ => none

def shared (c : Context) (xs : Tokens) : Option (Program × Tokens) := do
  let some init := c.initial | none
  let .word "var" :: .word sab :: .comma :: .word src :: .comma :: .word dst ::
    .semi :: xs ← integers c xs | none
  let (first,xs) ← buffer xs
  guard (first == sab)
  let xs ← assign src "Int32Array" sab c.input xs
  let xs ← assignList dst c.ctor init xs
  let (a,xs) ← transfer c src dst xs
  let (second,xs) ← buffer xs
  guard (second == sab)
  let xs ← assignList src "Int32Array" c.input xs
  let xs ← assign dst c.ctor sab init xs
  let (b,.word "var" :: xs) ← transfer c src dst xs | none
  let (left,.word "var" :: xs) ← buffer xs | none
  let (right,xs) ← buffer xs
  guard (c.allows [sab,src,dst,left,right])
  let xs ← assign src "Int32Array" left c.input xs
  let xs ← assign dst c.ctor right init xs
  let (d,tail) ← transfer c src dst xs
  return (⟨.shared,[a,b,d]⟩,tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (c,xs) ← Parser.beginCall (ts.map Lex.Token.kind)
  let (p,tail) ← Parser.single c xs <|> Parser.floating c xs <|> Parser.shared c xs
  guard (Parser.endCall p tail)
  return p

end JsProof.Test262.TypedArrayConversion
