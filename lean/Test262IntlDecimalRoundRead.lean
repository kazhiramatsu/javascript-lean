import Test262IntlDecimalRoundSyntax

/-!
Read inline matrices or a named immutable test-data literal. No makeInput hook. The source order of numbering systems is retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDecimalRound
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open Intl.Round (Alphabet)
namespace Read

def localeStart : List Lexeme := [.word "var",.word "locales",.eq,.lb,.word "new",.word "Intl",
  .dot,.word "NumberFormat",.lp,.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale"]
def lit (s : String) : Lexeme := .str (ascii s)
def languages : List Lexeme :=
  [.comma,lit "ar",.comma,lit "de",.comma,lit "th",.comma,lit "ja",.rb,.semi]
def systems (a b : Alphabet) : List Lexeme := [.word "var",.word "numberingSystems",.eq,.lb,
  lit a.label,.comma,lit b.label,.comma,lit "thai",.comma,lit "hanidec",.rb,.semi]
def opening : List Lexeme :=
  [.word "testNumberFormat",.lp,.word "locales",.comma,.word "numberingSystems",.comma,.lc]

def start (ts : Tokens) : Option (List Alphabet × Tokens) := do
  let t ← take (localeStart ++ languages) ts
  if let some u := take (systems .arab .latn) t then
    return ([.arab,.latn,.thai,.hanidec],u)
  let u ← take (systems .latn .arab) t
  return ([.latn,.arab,.thai,.hanidec],u)

def group (ts : Tokens) : Option (Suite × Tokens) := do
  let (options,t) ← bag 14 [] (← take opening ts)
  let (data,t) ← rows 66 [] (← take [.comma,.lc] t)
  let t ← take [.rp,.semi] t
  return (⟨options,data⟩,t)

def programs : Nat → List Suite → Tokens → Option (List Suite)
  | _,acc,[] => some acc.reverse
  | 0,_,_ => none
  | n+1,acc,t => do
    let (suite,t) ← group t
    programs n (suite::acc) t

def named (t : Tokens) : Option (List Suite) := do
  let (data,t) ← rows 66 [] (← take [.word "var",.word "testData",.eq,.lc] t)
  let (options,t) ← bag 14 [] (← take (.semi::opening) t)
  let [] ← take [.comma,.word "testData",.rp,.semi] t | none
  return [⟨options,data⟩]
end Read

def parse (ts : Tokens) : Option Program := do
  let (order,t) ← Read.start ts
  let xs ← Read.programs 15 [] t <|> Read.named t
  guard (!xs.isEmpty)
  return ⟨order,xs⟩
end JsProof.Test262.IntlDecimalRound
