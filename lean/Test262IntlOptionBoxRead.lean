import ObjectIntlOptionBoxKeys
import Test262IntlNumeralLex

/-!
Read the array-of-pairs and inherited-default programs as complete
scripts. Check computed expressions, arrow-token line constraints,
throwing null input, and the exact fields compared on each result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionBox
open Values Objects


open Intl.OptionBox
open Intl.Options (ascii)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

inductive Program where
  | pair (format : Format)
  | inherited (properties : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
abbrev Words := List Runtime.Lexeme

def sym : Words := [.word "Symbol",.lp,.rp]
def value : Specimen → Words
  | .truth => [.word "true"]
  | .seven => [.number 7]
  | .text => [.str (ascii "test")]
  | .fortyTwo => [.number 42]
  | .foo => [.str (ascii "foo")]
  | .plain => [.lc,.rc]
  | .symbol => sym

def box : Specimen → Words
  | .symbol => [.word "Object",.lp] ++ sym ++ [.rp]
  | .plain => value .plain
  | p =>
    let ctor := match p with
      | .truth => "Boolean"
      | .text | .foo => "String"
      | _ => "Number"
    [.word "new",.word ctor,.lp] ++ value p ++ [.rp]

def specimen (p : Specimen) : Words := [.lb] ++ value p ++ [.comma] ++ box p ++ [.rb]
def pairs := [Specimen.truth,.fortyTwo,.foo,.plain,.symbol]

def table : List Specimen → Words
  | [] => []
  | p::ps => specimen p ++ (if ps.isEmpty then [] else [.comma]) ++ table ps

def make (f : Format) : Words :=
  [.word "new",.word "Intl",.dot,.word f.name,.lp,.lb,.str (ascii "en-US"),.rb,.comma]
def store (f : Format) (name v : String) : Words :=
  [.word "const",.word name,.eq] ++ make f ++
    [.word v,.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi]

def checks : List String → Words
  | [] => []
  | k::ks => [.word "assert",.dot,.word "sameValue",.lp,.word "actual",.dot,.word k,.comma,
      .word "expected",.dot,.word k,.rp,.semi] ++ checks ks

def checkPair (f : Format) (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "toObjectResults",.eq,.lb] ++ table pairs ++
    [.rb,.semi,.word "toObjectResults",.dot,.word "forEach",.lp,.word "pair"]) ts
  guard (sameLine t)
  let t ← take ([.arrow,.lc,.word "const",.lb,.word "value",.comma,.word "result",.rb,.eq,
    .word "pair",.semi] ++ store f "actual" "value" ++ store f "expected" "result" ++ checks (fields f)
      ++ [.rc,.rp,.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp]) t
  guard (sameLine t)
  let [] ← take ([.arrow] ++ make f ++ [.word "null",.rp,.rp,.semi]) t | none
  return .pair f

def property (k v : String) : Words :=
  [.str (ascii k),.colon,.lc,.word "value",.colon,.str (ascii v),.comma,.rc,.comma]

def filled : Words :=
  [.word "Object",.dot,.word "defineProperties",.lp,.word "Object",.dot,.word "prototype",
    .comma,.lc] ++ property "style" "short" ++ property "numeric" "auto" ++ [.rc,.rp]

def relative (k v : String) : Words :=
  let msg := "options argument ${String(options)} should yield the correct value for \"" ++ k ++ "\""
  [.word "assert",.dot,.word "sameValue",.lp,.word "resolvedOptions",.dot,.word k,.comma,
    .str (ascii v),.comma,IntlNumeral.Read.template msg,.rp,.semi]

def checkRelative (ts : Tokens) : Option Program := do
  let (dirty,t) ← match take filled ts with
    | none => some (false,ts)
    | some (⟨.semi,_⟩::u) => some (true,u)
    | some (⟨.word "const",true⟩::u) => some (true,⟨.word "const",true⟩::u)
    | _ => none
  let t ← take ([.word "const",.word "optionsArguments",.eq,.lb] ++
    value .truth ++ [.comma] ++ value .text ++ [.comma] ++ value .seven ++ [.comma] ++ sym ++
    [.comma,.rb,.semi,.word "for",.lp,.word "const",.word "options",.word "of",.word "optionsArguments",
     .rp,.lc,.word "const",.word "rtf",.eq,.word "new",.word "Intl",.dot,.word "RelativeTimeFormat",
     .lp,.lb,.rb,.comma,.word "options",.rp,.semi,.word "const",.word "resolvedOptions",.eq,
     .word "rtf",.dot,.word "resolvedOptions",.lp,.rp,.semi]) t
  let [] ← take (relative "style" (if dirty then "short" else "long") ++
    relative "numeric" (if dirty then "auto" else "always") ++ [.rc]) t | none
  return .inherited dirty
end Read

def parse (ts : Tokens) : Option Program :=
  Read.checkRelative ts <|> Read.checkPair .date ts <|> Read.checkPair .number ts
end JsProof.Test262.IntlOptionBox
