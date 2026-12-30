import ObjectIntlNumeralReadback
import Test262IntlNumeralLex

/-!
Read the two arguments of the service constructor separately from
the expected resolvedOptions data. A repeated result name must refer
to the object created by the same iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumeral
open Values Objects


open Intl.Numeral
open Intl.Options (ascii)
open PromiseMethod (Reader take)

structure Test where
  request : Request
  locale : Option Text
  system : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | resolutions (service : Intl.Service) (tests : List Test)
  | included (queries : List Request) (seconds : Nat)
  deriving Repr, Lean.ToExpr

namespace Read

def objectRow : Reader Test := fun ts => do
  let (locale,t) ← text (← take [.lc,.word "locale",.colon] ts)
  let (opt,t) ← text (← take [.comma,.word "numberingSystem",.colon] t)
  let q ← input locale (some opt)
  let (result,t) ← text (← take [.comma,.word "resolved",.colon,.lc,.word "locale",.colon] t)
  let (system,t) ← text (← take [.comma,.word "numberingSystem",.colon] t)
  let t ← take [.rc] (comma t)
  return (⟨q,some result,system⟩,← take [.rc] (comma t))

def idOf : Intl.Service → Option String
  | .dateTime => some "dtf"
  | .duration => some "df"
  | .number => some "nf"
  | .relative => some "rtf"
  | _ => none

def assertion (field : String) : Words :=
  let label := "Resolved " ++ field ++ " for locale=${locale} with numberingSystem=${numberingSystem}"
  [.word "assert",.dot,.word "sameValue",.lp,.word "resolvedOptions",.dot,.word field,
    .comma,.word "resolved",.dot,.word field,.comma,template label,.rp,.semi]

def matrix (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "tests",.eq,.lb] ts
  let (items,t) ← rows objectRow (t.length+1) t
  let ⟨.word name,_⟩::t ← take [.semi,.word "for",.lp,.word "var",.lc,.word "locale",.comma,
    .word "numberingSystem",.comma,.word "resolved",.rc,.word "of",.word "tests",.rp,.lc,
    .word "var"] t | none
  let ⟨.word ctor,_⟩::t ← take [.eq,.word "new",.word "Intl",.dot] t | none
  let service ← Intl.Service.parse ctor
  guard ((← idOf service) = name)
  let t ← take [.lp,.word "locale",.comma,.lc,.word "numberingSystem",.rc,.rp,.semi,
    .word "var",.word "resolvedOptions",.eq,.word name,.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← take (assertion "locale") t
  let [] ← take (assertion "numberingSystem" ++ [.rc]) t | none
  return .resolutions service items

end Read
end JsProof.Test262.IntlNumeral
