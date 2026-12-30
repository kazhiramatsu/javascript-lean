import Test262SpeciesMetaRun
import Test262RegExpArrowScan

/-! Read keys from the program, preserve accessor and data cases,
and reject aliases, duplicate attributes and trailing operations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.SpeciesMeta
open Objects
open Values (Text Datum)
open PrimitiveHome (key address)
open Symbols (Constant)
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := RegExpArrowScan.lexAll

def safe (s : String) := Realm.scriptIdentifier s &&
  !["assert","verifyProperty","arguments","eval","INFINITY","undefined"].contains s

def family (s : String) := families.find? fun f => f.name == s
def accessor (s : Text) := accessors.find? fun a => Assignments.ascii a.name == s

def target : Reader Site
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
      .word ctor :: .comma :: .word "Symbol" :: .dot :: .word "species" :: .rp :: ts => do
    return (.species (← family ctor),ts)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
      .word "RegExp" :: .dot :: .word "prototype" :: .comma :: .text field :: .rp :: ts => do
    return (.field (← accessor field),ts)
  | _ => none

def expected (ts : Tokens) : Option Expected := do
  let attrs ← SymbolDescriptor.Parser.readFields 4 {} ts
  return ⟨attrs.value,← attrs.writable,← attrs.enumerable,← attrs.configurable⟩

def assertions : Tokens → Option Program
  | .word "assert" :: .lp :: .word "Symbol" :: .word "!==" :: .word "undefined" ::
      .comma :: .text _ :: .rp :: .semi :: .word "assert" :: .lp :: .word "Symbol" ::
      .dot :: .word "species" :: .word "!==" :: .word "undefined" :: .comma :: .text _ ::
      .rp :: .semi :: .word "verifyProperty" :: .lp :: .word "Symbol" :: .comma ::
      .text prop :: .comma :: .lc :: ts => do
    guard (prop == Assignments.ascii "species")
    return .fixed (← expected ts)
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word idn :: .gt :: ts => do
    guard (safe idn)
    let (s,.semi :: .word "verifyProperty" :: .lp :: .word ref :: .dot :: .word "get" ::
      .comma :: .text prop :: .comma :: .lc :: rest) ← target ts | none
    guard (ref == idn && prop == Assignments.ascii "name")
    return .getter idn s (← expected rest)
  | ts => assertions ts

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.SpeciesMeta
