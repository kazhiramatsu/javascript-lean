import Test262IntlIgnoredRead
import Test262IntlTestStringRead

/-!
Identify each argument list, helper scope and locale assertion, including the default locale indexOf check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPrototypeTaint
open Values Objects


open Intl.Ignored (Owner roster)
open PromiseMethod (take)
open IntlTestString.Read (Words literal literals)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Program where
  | collator | components | period | fraction | date | number | data | ext | omitted
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.taint : Program → List String
  | .collator => ["localeMatcher","kn","kf"]
  | .components => ["weekday","era","year","month","day","hour","minute","second","timeZone"]
  | .period => ["dayPeriod"]
  | .fraction => ["fractionalSecondDigits"]
  | .date | .number => ["localeMatcher"]
  | .data => ["dataLocale","nu","ca","co","locale"]
  | .ext => ["locale","extension","extensionIndex"]
  | .omitted => []

def Program.target : Program → Option Owner
  | .collator => some .collator
  | .components | .period | .fraction | .date => some .date
  | .number => some .number
  | _ => none

def Program.explicit (p : Program) := decide (p ≠ .omitted)
def Program.owners (p : Program) := match p.target with | some f => [f] | none => roster

namespace Read

def opening (p : Program) : Words :=
  if p.explicit then [.word "taintProperties",.lp,.lb] ++ literals p.taint ++ [.rb,.rp,.semi]
  else []

def creation (p : Program) : Words :=
  let name := if p.explicit then "locale" else "defaultLocale"
  let ctor : Words := match p.target with
    | none => [.word "Constructor"]
    | some f => [.word "Intl",.dot,.word f.name]
  let args : Words :=
    if p.explicit then [.word "undefined",.comma,.lc,.word "localeMatcher",.colon,literal "lookup",.rc]
    else []
  [.word "var",.word name,.eq,.word "new"] ++ ctor ++ [.lp] ++ args ++
    [.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",.semi]

def body (p : Program) : Words :=
  let head := creation p ++ [.word "assert",.lp,.word "isCanonicalizedStructurallyValidLanguageTag",.lp]
  if p.explicit then
    let ctor := (p.target.map Owner.name).getD "Constructor"
    head ++ [.word "locale",.rp,.comma,literal (ctor ++ " returns invalid locale "),.plus,
      .word "locale",.plus,literal ".",.rp,.semi]
  else
    let msg : Words := [literal "Default locale \"",.plus,.word "defaultLocale",.plus]
    head ++ [.word "defaultLocale",.rp,.comma] ++ msg ++
      [literal "\" is not canonicalized and structurally valid language tag.",.rp,.semi,
       .word "assert",.dot,.word "sameValue",.lp,.word "defaultLocale",.dot,.word "indexOf",
       .lp,literal "-u-",.rp,.comma,.minus,.number 1,.comma] ++ msg ++
       [literal "\" contains a Unicode locale extension sequence.",.rp,.semi]

def words (p : Program) :=
  opening p ++ (if p.target.isSome then body p
                else IntlIgnored.Read.opening ++ body p ++ [.rc,.rp,.semi])

def read (ts : Tokens) (p : Program) : Option Program := do
  let [] ← take (words p) ts | none
  return p
end Read

def parse (ts : Tokens) : Option Program :=
  let trySite := Read.read ts
  trySite .collator <|> trySite .components <|> trySite .period <|> trySite .fraction <|>
  trySite .date <|> trySite .number <|> trySite .data <|> trySite .ext <|> trySite .omitted
end JsProof.Test262.IntlPrototypeTaint
