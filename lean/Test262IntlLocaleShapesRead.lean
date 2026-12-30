import ObjectIntlLocaleShapesRecords
import Test262IntlOptionBoxRead

/-!
Only the pair-loop uses ASI after resolvedOptions(). A line break
or an actual semicolon is mandatory there and a line break before
an arrow is forbidden. Consume every observed key in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleShapes
open Objects


open Intl.LocaleShapes
open Intl.OptionBox (Format fields)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

inductive Program where
  | defaultValue (format : Format)
  | arrayLike | direct | wrappers
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.service : Program → Format
  | .defaultValue f => f
  | _ => .number

def Program.construct : Program → Bool
  | .arrayLike | .direct => false
  | _ => true

def Program.pairs : Program → List (Shape × Shape)
  | .defaultValue _ => [(.standard .missing,.explicit)]
  | .arrayLike => [(.standard .indexed,.standard (.array true))]
  | .direct => [(.standard .direct,.standard (.array true))]
  | .wrappers => roster.map fun p => (.standard (.value p),.standard (.wrapper p))

namespace Read
abbrev Words := List Runtime.Lexeme
abbrev checks := IntlOptionBox.Read.checks
def en := Runtime.Lexeme.str Intl.LocaleShapes.identifier
def like : Words := [.lc,.word "length",.colon,.number 1,.comma,.number 0,.colon,en,.rc]

def init (f : Format) (varName : String) (create : Bool) (args : Words) : Words :=
  [.word "const",.word varName,.eq] ++ (if create then [.word "new"] else []) ++
  [.word "Intl",.dot,.word f.name,.lp] ++ args ++ [.rp,.dot,.word "resolvedOptions",.lp,.rp]

def plain (p : Program) (left right : Words) : Words :=
  init p.service "actual" p.construct left ++ [.semi] ++ init p.service "expected" p.construct right ++
  [.semi] ++ checks (fields p.service)

def defaultArgs : Words :=
  [.lb,.rb,.comma,.word "Object",.dot,.word "create",.lp,.word "null",.rp]

def endStatement (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.semi,_⟩::tail => some tail
  | ⟨_,true⟩::_ => some ts
  | _ => none

def loop (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "toObjectResults",.eq,.lb] ++
    IntlOptionBox.Read.table (roster.map Item.source) ++
    [.rb,.semi,.word "toObjectResults",.dot,.word "forEach",.lp,.word "pair"]) ts
  guard (sameLine t)
  let t ← take ([.arrow,.lc,.word "const",.lb,.word "value",.comma,.word "result",.rb,.eq,
    .word "pair",.semi] ++ init .number "actual" true [.word "value"] ++ [.semi] ++
    init .number "expected" true [.word "result"]) t
  let t ← endStatement t
  let t ← take (checks (fields .number) ++
    [.rc,.rp,.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp]) t
  guard (sameLine t)
  let [] ← take [.arrow,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.word "null",.rp,.rp,.semi] t | none
  return .wrappers

def ordinary (ts : Tokens) (p : Program) (left right : Words) : Option Program := do
  let [] ← take (plain p left right) ts | none
  return p
end Read

def parse (ts : Tokens) : Option Program :=
  Read.ordinary ts (.defaultValue .date) [] Read.defaultArgs <|>
  Read.ordinary ts (.defaultValue .number) [] Read.defaultArgs <|>
  Read.ordinary ts .arrayLike Read.like [.lb,Read.en,.rb] <|>
  Read.ordinary ts .direct [Read.en] [.lb,Read.en,.rb] <|>
  Read.loop ts
end JsProof.Test262.IntlLocaleShapes
