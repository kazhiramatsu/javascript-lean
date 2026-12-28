import Test262RegExpRelationRun
import Test262RegExpMarkRead

/-! A closed literal with an own RegExp constructor is admitted only
along the truthy shortcut. For genuine RegExp receivers both identity
and fresh-copy paths are supported. Every statement reuses the same
variable, with neither a new target nor an override argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRelation
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpMark (RHS Edit)
open RegExpMark.Parser (localName statement)
open BigIntMethod.Parser (close)

def form : Reader Form
  | .lc :: .word "constructor" :: .colon :: .word "RegExp" :: .rc :: ts =>
    some (.plain,ts)
  | ts => do
    let (s,tail) ← RegExpCopy.Parser.origin ts
    return (.branded s,tail)

def positive : RHS → Bool
  | .primitive d => Objects.Properties.truthy (.primitive d)
  | _ => true

def supported : Form → Edit → Bool
  | .plain,e => decide (e.target = .marker) && positive e.value
  | .branded _,_ => true

def comparison : String → Option Bool
  | "sameValue" => some true
  | "notSameValue" => some false
  | _ => none

def assertion (name : String) : Reader Bool
  | .word "assert" :: .dot :: .word method :: .lp :: .word "RegExp" :: .lp ::
      .word input :: .rp :: .comma :: .word ref :: tail => do
    guard (input = name ∧ ref = name)
    return (← comparison method,← close none tail)
  | _ => none

def statements (name : String) (f : Form) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | k+1,ts => do
    let (e,ts) ← statement name ts
    guard (supported f e)
    let (same,tail) ← assertion name ts
    return ⟨e,same⟩ :: (← statements name f k tail)
  | _,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: ts => do
    guard (localName [] name)
    let (f,.semi :: rest) ← form ts | none
    guard (!rest.isEmpty)
    return ⟨f,← statements name f rest.length rest⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (RegExpMark.Parser.kinds false ts)

end JsProof.Test262.RegExpRelation
