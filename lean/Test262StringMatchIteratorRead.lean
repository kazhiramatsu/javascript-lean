import Test262StringMatchIteratorRun

/-! One bound string literal, a nullish matchAll call and a complete
validator list. Script bindings may not shadow the harness or globals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMatchIterator
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open Values (Text)
open Objects.Strings.MatchCreation (Input)
open Objects.Strings.RegExpIteration (Match)
open TypedArrayBrands (Tokens Reader)

def localName (name : String) :=
  Realm.scriptIdentifier name && !["buildString","printCodePoint","printStringCodePoints",
    "testPropertyEscapes","testPropertyOfStrings","testExtendedCharacterClass",
    "matchValidator","compareArray","assert"].contains name

def params : Reader Input
  | .word "null" :: .rp :: xs => some (.null,xs)
  | .word "undefined" :: .rp :: xs | .rp :: xs => some (.undef,xs)
  | _ => none

def entries : Nat → Reader (List Text)
  | _,.rb :: rest => some ([],rest)
  | n+1,.text x :: .comma :: rest => do
    let (xs,tail) ← entries n rest
    return (x :: xs,tail)
  | _,.text x :: .rb :: rest => some ([x],rest)
  | _,_ => none

def subject (name : String) (s : Text) : Reader Text
  | .word v :: rest => if v = name then some (s,rest) else none
  | .text x :: rest => some (x,rest)
  | _ => none

def validator (name : String) (s : Text) : Reader Match
  | .word "matchValidator" :: .lp :: .lb :: xs => do
    let (es,.comma :: .decimal i :: .comma :: rest) ← entries xs.length xs | none
    guard (i ≤ Objects.ArraySearch.limit)
    let (t,.rp :: tail) ← subject name s rest | none
    return (⟨es,i,t⟩,tail)
  | _ => none

def validators (name : String) (s : Text) : Nat → Reader (List Match)
  | _,.rb :: rest => some ([],rest)
  | n+1,xs => do
    let (v,more) ← validator name s xs
    match more with
    | .rb :: rest => return ([v],rest)
    | .comma :: rest =>
      let (vs,tail) ← validators name s n rest
      return (v :: vs,tail)
    | _ => none
  | 0,_ => none

def script : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .text s :: .semi :: .word "assert" ::
      .dot :: .word "compareIterator" :: .lp :: .word recv :: .dot ::
      .word "matchAll" :: .lp :: xs => do
    guard (localName name ∧ name = recv)
    let (arg,.comma :: .lb :: rest) ← params xs | none
    let (tests,.rp :: .semi :: []) ← validators name s rest.length rest | none
    return ⟨s,arg,tests⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.script (ts.map (·.kind))

end JsProof.Test262.StringMatchIterator
