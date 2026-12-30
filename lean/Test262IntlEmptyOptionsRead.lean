import Test262IntlEmptyOptionsLex

/-!
Read each tested option and expected value, the receiver binding,
prototype edits, calls and spread argument lists in execution order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlEmptyOptions
open Values Objects


open Intl.EmptyOptions
open Intl.Snapshot (Family)
open Intl.Options (ascii)
open PromiseMethod (take)

namespace Read
def receiver : Family → String
  | .relative => "rtf"
  | .list => "lf"
  | .segmenter => "segmenter"

def explanation (f : Family) (prop : String) :=
  let how := if f = .relative then "fallback" else "correct"
  IntlNumeral.Read.template ("Calling with ${args.length} empty arguments should yield the "
    ++ how ++ " value for \"" ++ prop ++ "\"")

def checks (f : Family) : Intl.Options.Record.Results → Words
  | [] => []
  | (k,v)::tail =>
    [.word "assert",.dot,.word "sameValue",.lp,.word "resolvedOptions",.dot,.word k,.comma,
      .str v,.comma,explanation f k,.rp,.semi] ++ checks f tail

def ownCheck : Words :=
  [.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "resolvedOptions",.comma,.str (ascii "lineBreakStyle"),.rp,
    .comma,explanation .segmenter "lineBreakStyle",.rp,.semi]

def list : Words :=
  [.word "const",.word "optionsArguments",.eq,.lb,.lb,.rb,.comma,.lb,.lb,.rb,.rb,.comma,
    .lb,.lb,.rb,.comma,.word "undefined",.rb,.comma,.rb,.semi,.word "for",.lp,.word "const",
    .word "args",.word "of",.word "optionsArguments",.rp,.lc]

def make (s : String) : Words := [.word "new",.word "Intl",.dot,.word s,.lp]
def read : Words := [.dot,.word "resolvedOptions",.lp,.rp,.dot]

def body (f : Family) : Words :=
  [.word "const",.word (receiver f),.eq] ++ make f.service.name ++
    [spread,.word "args",.rp,.semi,.word "const",.word "resolvedOptions",.eq,.word (receiver f),
      .dot,.word "resolvedOptions",.lp,.rp,.semi] ++ checks f (f.slots false) ++
    (if f = .segmenter then ownCheck else []) ++ [.rc]

def poison (p : Poison) (ts : Tokens) : Option Program := do
  let t ← setup p ts
  let rest := match p with
    | .nested => make "RelativeTimeFormat" ++ [.rp,.semi]
    | .fields f => list ++ body f
  let [] ← take rest t | none
  return .poison p

def bind (k : String) (v : Runtime.Lexeme) : Words :=
  [.word "Object",.dot,.word "prototype",.dot,.word k,.eq,v,.semi]
def compare (obj k : String) (v : Runtime.Lexeme) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word obj] ++ read ++ [.word k,.comma,v,.rp,.semi]

def en (name : String) := make name ++ [.str (ascii "en"),.rp]
def declare (dest : String) : Words := [.word "let",.word dest,.eq]

def plural : Words :=
  bind "type" (.str (ascii "ordinal")) ++ bind "notation" (.str (ascii "compact")) ++
    declare "pluralRules" ++ en "PluralRules" ++ [.semi] ++
    compare "pluralRules" "type" (.str (ascii "cardinal")) ++
    compare "pluralRules" "notation" (.str (ascii "standard"))

def param : Owner → String
  | .collator => "defaultSensitivity"
  | .dateTime => "defaultYear"
  | .number => "defaultMaximumFractionDigits"

def edit : Owner → Runtime.Lexeme
  | .collator => .str (ascii "base")
  | .number => .number 1
  | .dateTime => .str (ascii "2-digit")

def assignment (o : Owner) : Words :=
  let obj := if o = .collator then "collator" else "formatter"
  let create := en o.service.name
  declare (param o) ++ create ++ read ++ [.word o.property,.semi] ++
    bind o.property (edit o) ++ declare obj ++ create ++ [.semi] ++
    compare obj o.property (.word (param o))

def writes (o : Owner) (ts : Tokens) : Option Program := do
  let [] ← take (assignment o) ts | none
  return .compare o

def edits (ts : Tokens) : Option Program := do
  let [] ← take plural ts | none
  return .plural
end Read

def parse (ts : Tokens) : Option Program :=
  Read.writes .number ts <|> Read.writes .dateTime ts <|> Read.writes .collator ts <|>
  Read.edits ts <|> Read.poison (.fields .list) ts <|> Read.poison (.fields .relative) ts <|>
  Read.poison (.fields .segmenter) ts <|> Read.poison .nested ts
end JsProof.Test262.IntlEmptyOptions
