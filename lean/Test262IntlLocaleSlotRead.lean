import ObjectIntlLocaleSlotCopy
import ObjectIntlLocaleSlotMixed
import Test262IntlKeywordLex

/-!
Recognize the complete patched-class body and exact assertion targets.
All input tags and expected result strings are read from the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleSlot
open Values Objects


abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlKeyword.lexAll
open Intl.LocaleSlot (Batch Trial)

inductive Program where
  | mixed (b : Batch) (expected : List Text)
  | patched (one two three : Text)
  | copy (region collation : Trial)
  | shape (prototype : Bool) (raw : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlKeyword.Read (same construct call strings)
open IntlNumeral.Read (text)
open Intl.Options (ascii)
abbrev Words := List Runtime.Lexeme

def init (v : String) : Words := [.word "const",.word v,.eq]
def canonical : Words := [.word "Intl",.dot,.word "getCanonicalLocales",.lp]

def mixed (ts : Tokens) : Option Program := do
  let (a,t) ← text (← take (call "compareArray" ++ canonical ++ [.lb]) ts)
  let (b,t) ← text (← take ([.comma] ++ construct) t)
  let (c,t) ← text (← take [.rp,.comma] t)
  let (d,t) ← text (← take ([.comma] ++ construct) t)
  let (v,t) ← text (← take [.comma,.lc,.str (ascii "calendar"),.colon] t)
  let (e,t) ← text (← take [.rc,.rp,.comma] t)
  let (f,t) ← text (← take ([.comma] ++ construct) t)
  let (expected,t) ← strings 7 (← take [.rp,.comma,.rb,.rp,.comma,.lb] t)
  let [] ← take [.rp,.semi] t | none
  return .mixed ⟨a,b,c,d,v,e,f⟩ expected

def subclass : Words :=
  [.word "class",.word "PatchedLocale",.word "extends",.word "Intl",.dot,.word "Locale",.lc,
   .word "constructor",.lp,.word "tag",.comma,.word "options",.rp,.lc,
   .word "super",.lp,.word "tag",.comma,.word "options",.rp,.semi,.rc,
   .word "toString",.lp,.rp,.lc,.word "assert",.lp,.word "false",.comma,
   .str (ascii "toString should not be called"),.rp,.rc,.rc]

def atIndex (i : Nat) (value : String) : Words :=
  same ++ [.word "res",.lb,.number i,.rb,.comma,.word value,.rp,.semi]

def result (input : Words) (n : Nat) : Words :=
  [.word "res",.eq] ++ canonical ++ input ++ [.rp,.semi] ++ same ++
  [.word "res",.dot,.word "length",.comma,.number n,.rp,.semi]

def patched (ts : Tokens) : Option Program := do
  let (s,t) ← text (← take (init "tag") ts)
  let (v,t) ← text (← take ([.semi] ++ init "tag2") t)
  let (u,t) ← text (← take ([.semi] ++ init "tag3") t)
  let t ← take ([.semi] ++ init "loc" ++ construct ++ [.word "tag",.rp,.semi] ++
    subclass ++ init "ploc" ++ [.word "new",.word "PatchedLocale",.lp,.word "tag2",.rp,
      .semi,.word "let"]) t
  let [] ← take (result [.word "loc"] 1 ++ atIndex 0 "tag" ++
    result [.word "ploc"] 1 ++ atIndex 0 "tag2" ++
    result [.lb,.word "loc",.comma,.word "tag3",.comma,.word "ploc",.rb] 3 ++
    atIndex 0 "tag" ++ atIndex 1 "tag3" ++ atIndex 2 "tag2") t | none
  return .patched s v u

def assertion (obj : String) (collation : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let path : Words := if collation then [.word "collation"] else [.word "toString",.lp,.rp]
  let (value,t) ← text (← take (same ++ [.word obj,.dot] ++ path ++ [.comma]) ts)
  let (_,t) ← text (← take [.comma] t)
  return (value,← take [.rp,.semi] t)

def pair (x y : String) (collation : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let (s,t) ← text (← take (init x ++ construct) ts)
  let prop := if collation then "collation" else "region"
  let (v,t) ← text (← take ([.rp,.semi] ++ init y ++ construct ++
    [.word x,.comma,.lc,.word prop,.colon]) t)
  let (a,t) ← assertion x false (← take [.rc,.rp,.semi] t)
  let (b,t) ← assertion y false t
  if collation then
    let (c,t) ← assertion x true t
    let (d,t) ← assertion y true t
    return (⟨s,.collation v,a,b,some (c,d)⟩,t)
  return (⟨s,.region v,a,b,none⟩,t)

def copy (ts : Tokens) : Option Program := do
  let (r,t) ← pair "enUS" "enGB" false ts
  let (c,[]) ← pair "zhUnihan" "zhZhuyin" true t | none
  return .copy r c

def shape (proto : Bool) (ts : Tokens) : Option Program := do
  let introWords := if proto then init "value" else
    same ++ [.word "Object",.dot,.word "isExtensible",.lp]
  let (s,t) ← text (← take (introWords ++ construct) ts)
  let suffix : Words := if proto then [.rp,.semi] ++ same ++
    [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "value",.rp,.comma,
      .word "Intl",.dot,.word "Locale",.dot,.word "prototype"]
    else [.rp,.rp,.comma,.word "true"]
  let (_,t) ← text (← take (suffix ++ [.comma]) t)
  let [] ← take [.rp,.semi] t | none
  return .shape proto s
end Read

def parse : Tokens → Option Program
  | ts@(⟨.word "const",_⟩::⟨.word "value",_⟩::_) => Read.shape true ts
  | ts@(⟨.word "const",_⟩::⟨.word "tag",_⟩::_) => Read.patched ts
  | ts@(⟨.word "const",_⟩::⟨.word "enUS",_⟩::_) => Read.copy ts
  | ts@(⟨.word "assert",_⟩::_::⟨.word "compareArray",_⟩::_) => Read.mixed ts
  | ts => Read.shape false ts
end JsProof.Test262.IntlLocaleSlot
