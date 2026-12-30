import Test262IntlDisplayCodeRead
import ObjectIntlDisplayVariantsSchedule

/-!
Read every source row and the nested for-in, filter, join and compound assignments. The predicate must return its comparison, so a line terminator after return is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayVariants
open Values Objects


open Intl.DisplayVariants (Entry Cell Table)
open Intl.Options (ascii)
open PromiseMethod (take Reader sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll
namespace Read
abbrev Words := List Runtime.Lexeme
def literal (s : String) := Runtime.Lexeme.str (ascii s)
def binding (name : String) : Words := [.word "var",.word name,.eq]

def record : Reader Entry := fun ts => do
  let ⟨.str code,_⟩::t ← take [.lc,.word "subtag",.colon] ts | none
  let ⟨.str label,_⟩::t ← take [.comma,.word "description",.colon] t | none
  return (⟨code,label⟩,← take [.rc] t)

def remaining : Nat → Reader Table
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← record ts
    match t with
    | ⟨.comma,_⟩::u =>
      let (xs,last) ← remaining n u
      return (x::xs,last)
    | _ => return ([x],← take [.rb,.semi] t)

def list (name : String) : Reader Table := fun ts => do
  let t ← take (binding name ++ [.lb]) ts
  remaining 10 t

def callback (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "notEmpty",.lp,.word "subtag",.rp,.lc,.word "return"] ts
  guard (sameLine t)
  take [.word "subtag",.word "!==",literal "",.semi,.rc] t

def loop (key name : String) : Words :=
  [.word "for",.lp,.word "var",.word key,.word "in",.word name,.rp,.lc]

def select (name index field : String) : Words :=
  [.word name,.lb,.word index,.rb,.dot,.word field]

def form (name field sep : String) : Words :=
  binding name ++ [.lb] ++ select "languages" "l" field ++ [.comma] ++
    select "scripts" "s" field ++ [.comma] ++ select "regions" "r" field ++ [.comma] ++
    select "variants" "v" field ++ [.rb,.dot,.word "filter",.lp,.word "notEmpty",.rp,
      .dot,.word "join",.lp,literal sep,.rp,.semi]

def submit : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "displayNames",.dot,
    .word "of",.lp,.word "languageTag",.rp,.comma,literal "string",.comma,
    .word "languageDescription",.plus,literal ": ",.plus,.word "languageTag",.rp,.semi]

def condition (key : String) : Words := [.word "if",.lp] ++ select "variants" key "subtag" ++
  [.word "!==",literal ""]

def extra (name sep field : String) : Words :=
  [.word name,.addEq,literal sep,.plus] ++ select "variants" "vAdditional" field ++ [.semi]

def outer : Words :=
  IntlDisplayCode.Read.create .language ++ loop "l" "languages" ++ loop "s" "scripts" ++
    loop "r" "regions" ++ loop "v" "variants" ++
    form "languageTag" "subtag" "-" ++ form "languageDescription" "description" ", " ++ submit

def inner : Words :=
  condition "v" ++ [.rp,.lc] ++ loop "vAdditional" "variants" ++
    condition "vAdditional" ++ [.both,.word "vAdditional",.word "!==",.word "v",.rp,.lc] ++
    extra "languageTag" "-" "subtag" ++ extra "languageDescription" ", " "description" ++
    submit ++ [.rc,.rc,.rc,.rc,.rc,.rc,.rc]
end Read
abbrev Program := Intl.DisplayVariants.Tables
def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.list "languages" ts
  let (b,t) ← Read.list "scripts" t
  let (c,t) ← Read.list "regions" t
  let (d,t) ← Read.list "variants" t
  let t ← Read.callback t
  let t ← take Read.outer t
  let [] ← take Read.inner t | none
  return ⟨a,b,c,d⟩

end JsProof.Test262.IntlDisplayVariants
