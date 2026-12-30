import Test262IntlCollatorKeysRun
import Test262IntlNumeralLex
import Test262IntlLocaleCut

/-!
Read the locale and option from each object in the matrix. The
destructuring target, option shorthand, receiver name, result property
and diagnostic template have to name the same field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorKeys
open Values Objects


open Intl.CollatorKeys
open Intl.Options (ascii)
open Intl.Preference (Features)
open Values (Text)

open IntlNumeral.Read (text comma template rows)
open PromiseMethod (Reader take)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '?' then some (.symbol (.word "?"),cs)
  else IntlNumeral.Read.sourceToken line c cs

def lexAll := IntlLocaleCut.lexAll next

def literal : Reader Intl.CollatorKeys.Literal
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | _ => none

def axisOf : String → Option Axis
  | "caseFirst" => some .kf
  | "numeric" => some .kn
  | "collation" => some .co
  | _ => none

def row (ts : Tokens) : Option (Test × Tokens) := do
  let (tag,t) ← text (← take [.lc,.word "locale",.colon] ts)
  let ⟨.word name,_⟩::⟨.colon,_⟩::t ← take [.comma] t | none
  let a ← axisOf name
  let (option,t) ← literal t
  let q ← Trial.read a tag option
  let (loc,t) ← text (← take [.comma,.word "resolved",.colon,.lc,.word "locale",.colon] t)
  let (expected,t) ← literal (← take [.comma,.word name,.colon] t)
  let t ← take [.rc] (comma t)
  return (⟨q,⟨loc,expected⟩⟩,← take [.rc] (comma t))

def construct : Words := [.word "new",.word "Intl",.dot,.word "Collator",.lp]
def resolve (name : String) : Words :=
  [.word name,.dot,.word "resolvedOptions",.lp,.rp]
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

def optionalGuard (a : Axis) : Words :=
  if a = .co then [] else
    [.word "if",.lp,.bang,.word "resolvedOptions",.dot,.word "hasOwnProperty",
      .lp,.str (ascii a.name),.rp,.rp,.lc,.word "continue",.semi,.rc]

def assertion (a : Axis) (field : String) : Words :=
  let label := "Resolved " ++ field ++ " for locale=${locale} with " ++ a.name ++ "=${" ++ a.name ++ "}"
  same ++ [.word "resolvedOptions",.dot,.word field,.comma,
    .word "resolved",.dot,.word field,.comma,template label,.rp,.semi]

def matrix (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "tests",.eq,.lb] ts
  let (tests,t) ← rows row (t.length+1) t
  let ⟨.word name,_⟩::t ← take [.semi,.word "for",.lp,.word "var",.lc,.word "locale",.comma] t | none
  let a ← axisOf name
  let t ← take [.comma,.word "resolved",.rc,.word "of",.word "tests",.rp,.lc,
    .word "var",.word "coll",.eq] t
  let t ← take (construct ++ [.word "locale",.comma,.lc,.word name,.rc,.rp,.semi,
    .word "var",.word "resolvedOptions",.eq] ++ resolve "coll" ++ [.semi]) t
  let t ← take (optionalGuard a) t
  let [] ← take (assertion a "locale" ++ assertion a name ++ [.rc]) t | none
  return .table a tests

end JsProof.Test262.IntlCollatorKeys
