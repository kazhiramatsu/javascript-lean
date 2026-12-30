import ObjectIntlIgnoredComparison
import Test262PromiseMethodLex

/-!
Require each callback branch, its equality operator and exact assertion
diagnostic. The same-service escape only occurs for the two legacy-capable
constructor targets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIgnored
open Values Objects


open Intl.Ignored
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev Program := Target
abbrev lexAll := PromiseMethod.lexAll

namespace Read
abbrev Words := List Runtime.Lexeme

def opening : Words := [.word "testWithIntlConstructors",.lp,.word "function",.lp,
    .word "Constructor",.rp,.lc]

def whenDistinct (t : Target) : Words :=
  match t with
  | .collator => []
  | _ => [.word "if",.lp,.word "Constructor",.same,.word "Intl",.dot,.word t.owner.name,
      .rp,.word "return",.semi]

def second : Words :=
  [.word "if",.lp,.word "Constructor",.word "!==",.word "Intl",.dot,.word "Collator",.both,
    .word "Constructor",.word "!==",.word "Intl",.dot,.word "NumberFormat",.both,
    .word "Constructor",.word "!==",.word "Intl",.dot,.word "DateTimeFormat",.rp,
    .lc,.word "return",.semi,.rc]

def messageText (t : Target) (useNew : Bool) : String :=
  t.owner.name ++ " object created with " ++
    (if useNew then "\"new\"" else "constructor as function") ++
    " was not ignored as this-value."

def one (t : Target) (useNew : Bool) : Words :=
  [.word "obj",.eq] ++ (if useNew then [.word "new"] else []) ++
  [.word "Constructor",.lp,.rp,.semi,.word "newObj",.eq,.word "Intl",.dot,.word t.owner.name,.dot,
    .word "call",.lp,.word "obj",.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "obj",
    .comma,.word "newObj",.comma,.str (Intl.Options.ascii (messageText t useNew)),.rp,.semi]

def words (t : Target) : Words :=
  opening ++ whenDistinct t ++ [.word "var",.word "obj",.comma,.word "newObj",.semi] ++
  one t true ++ second ++ one t false ++ [.rc,.rp,.semi]

def read (ts : Tokens) (t : Target) : Option Program := do
  let [] ← take (words t) ts | none
  return t
end Read

def parse (ts : Tokens) : Option Program :=
  Read.read ts .collator <|> Read.read ts .number <|> Read.read ts .date
end JsProof.Test262.IntlIgnored
