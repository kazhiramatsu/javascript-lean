import ObjectIntlTestStringHarness
import Test262IntlSignSyntax

/-!
Read the complete testOption application, including noReturn, local
extra dictionaries and order. The source list controls which cases are
executed. The full GetOption choice table is a separate object rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTestString
open Values Objects


open Intl.TestString
open Intl.Options (ascii)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSign.lexAll
abbrev Program := List Site
namespace Read
abbrev Words := IntlSign.Read.Words
abbrev literal := IntlSign.Read.literal

def literals : List String → Words
  | [] => []
  | [s] => [literal s]
  | s::t => literal s :: .comma :: literals t

def options : Site → Words
  | .style => [.comma,.lc,.word "extra",.colon,.lc,literal "currency",.colon,.lc,
    .word "currency",.colon,literal "CNY",.rc,.rc,.rc]
  | .currencyDisplay true => [.comma,.lc,.word "extra",.colon,.lc,.word "any",.colon,.lc,
    .word "style",.colon,literal "currency",.comma,.word "currency",.colon,literal "XDR",.rc,.rc,.rc]
  | k => if k.noReturn then [.comma,.lc,.word "noReturn",.colon,.word "true",.rc] else []

def args (k : Site) : Words :=
  let defaultArg := if k = .currencyDisplay false then Runtime.Lexeme.word "undefined"
    else literal k.fallback
  [.word "testOption",.lp,.word "Intl",.dot,.word k.owner.name,.comma,literal k.key,.comma,
    literal "string",.comma,.lb] ++ literals k.values ++ [.rb,.comma,defaultArg] ++
    options k ++ [.rp,.semi]

def scripts : List Program :=
  [[.locale .collator],[.locale .date],[.locale .number],[.locale .duration],
    [.formatMatcher],[.priority],[.style],[.usage],[.sensitivity],
    [.currencyDisplay true,.currencyDisplay false]]

def choose (ts : Tokens) : List Program → Option Program
  | [] => none
  | program::rest =>
    match take (program.flatMap args) ts with
    | some [] => some program
    | _ => choose ts rest

end Read

def parse (ts : Tokens) := Read.choose ts Read.scripts
end JsProof.Test262.IntlTestString
