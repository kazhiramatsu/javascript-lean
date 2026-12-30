import Test262SpeciesIdentitySyntax

/-! The derived class is empty. Its name and the base name must be
distinct. A line break after return cannot manufacture a value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)
open TypedArrayBrands (Tokens)
open SpeciesMeta (family safe)

def subclass (name : String) (f : Family) : Tokens → Option Program
  | [.word "assert",.dot,.word "sameValue",.lp,.word lhs,.lb,.word "Symbol",.dot,
      .word "species",.rb,.comma,.word rhs,.rp,.semi] => do
    guard (lhs == name && (rhs == name || rhs == f.name))
    return .extend name f (rhs == f.name)
  | _ => none

def read : Tokens → Option Program
  | .word "class" :: .word name :: .word "extends" :: .word parent ::
      .lc :: .rc :: .semi :: rest => do
    let f ← family parent
    guard (safe name && name != parent)
    subclass name f rest
  | .word "function" :: rest => do
    let (d,tail) ← declaration (.word "function" :: rest)
    let rows ← assertions (some d) 64 tail
    guard (!rows.isEmpty)
    return .helper d rows
  | ts => do
    let rows ← assertions none 64 ts
    guard (!rows.isEmpty)
    return .direct rows

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  read (ts.map Lex.Token.kind)

abbrev lexAll := RegExpArrowScan.lexAll

end JsProof.Test262.SpeciesIdentity
