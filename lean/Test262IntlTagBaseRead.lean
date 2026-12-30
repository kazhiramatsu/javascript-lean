import Test262IntlTagAliasProgram

/-!
Object.getOwnPropertyNames with two successive forEach calls, explicit
negative arrays and the Object.entries forms. Preserve the test data
messages exactly, including the older wording of one positive assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagBase
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev Rows := IntlTagOrder.Rows
abbrev lexAll := IntlTagOrder.lexAll

inductive Program where
  | names (rows : Rows)
  | entries (rows : Rows)
  | legacy (irregular regular : List Text) (rows : Rows)
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read
abbrev Words := List Runtime.Lexeme
abbrev old := "regularGrandfatheredUTS35"
abbrev fixed := "canonicalizedTags"
abbrev first := "irregularGrandfathered"
abbrev second := "regularGrandfatheredNonUTS35"
abbrev canonical := "canonicalizedTag"
abbrev same := IntlTagOrder.Read.same
abbrev literal := IntlTagOrder.Read.literal

def each : Words :=
  [.dot,.word "forEach",.lp,.word "function",.lp,.word "tag",.rp,.lc]
def table (name : String) : Words :=
  [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word name,.rp] ++ each
def finish : Words := [.rc,.rp,.semi]
def get (name : String) : Words := [.word name,.lb,.word "tag",.rb]

def message (v suffix : String) : Words :=
  [.comma,.str (ascii "Test data \""),.plus,.word v,.plus,
    .str (ascii ("\" " ++ suffix)),.rp,.semi]

def visit (name label : String) : Words :=
  table name ++ [.word "var",.word canonical,.eq] ++ get name ++
  [.semi,.word "assert",.lp] ++ IntlTagAlias.Read.invoke canonical ++
  message canonical (label ++ " structurally valid language tag.") ++ finish ++
  table name ++ [.word "var",.word "canonicalLocales",.eq] ++ IntlTagOrder.Read.localeCall "tag" ++
  [.semi] ++ same ++ [.word "canonicalLocales",.dot,.word "length",.comma,.number 1,.rp,.semi] ++
  same ++ [.word "canonicalLocales",.lb,.number 0,.rb,.comma] ++ get name ++ [.rp,.semi] ++ finish

def names (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word fixed,.eq,.lc] ts
  let (rows,t) ← literal 19 t <|> literal 1 t
  let [] ← take (visit fixed "is not canonicalized and") t | none
  return .names rows

def entries (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "testData",.eq,.lc] ts
  let (rows,t) ← literal 4 t <|> literal 16 t
  let [] ← take (IntlTagAlias.Read.entries "tag" "canonical" ++
    IntlTagAlias.Read.valid "canonical" "canonicalized" ++
    IntlTagAlias.Read.result "tag" "canonical" ++ [.rc]) t | none
  return .entries rows

def negative (name : String) : Words :=
  [.word name] ++ each ++ same ++ IntlTagAlias.Read.invoke "tag" ++
  [.comma,.word "false"] ++ message "tag" "is not a structurally valid language tag." ++ finish

def list (ts : Tokens) (name : String) (n : Nat) : Option (List Text × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.lb] ts
  let (items,t) ← IntlKeyword.Read.strings (n+1) t
  return (items,← take [.semi] t)

def legacy (ts : Tokens) : Option Program := do
  let (a,t) ← list ts first 17
  let (b,t) ← list t second 4
  let t ← take [.word "var",.word old,.eq,.lc] t
  let (rows,t) ← literal 5 t
  let [] ← take (negative first ++ negative second ++ visit old "is a canonicalized and") t | none
  return .legacy a b rows

end Read

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "canonicalizedTags",_⟩::_ => Read.names ts
  | ⟨.word "var",_⟩::⟨.word "irregularGrandfathered",_⟩::_ => Read.legacy ts
  | ⟨.word "const",_⟩::_ => Read.entries ts
  | _ => none
end JsProof.Test262.IntlTagBase
