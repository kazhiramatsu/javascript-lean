import Test262IntlKeywordLex

/-!
Read the preferred value from a Unicode extension, distinguish an empty
slot from absence, and verify the method name, getter and expected list
separately. A missing semicolon before the next statement needs a line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlKeyword
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def collection (k : K) := k.name ++ "s"

def message (name : String) := template (name ++ " with locale \"${locale}\"")

def body (k : K) (ts : Tokens) : Option Tokens := do
  let t ← take (bindName "loc" ++ construct ++ [.word "locale",.rp]) ts
  let t ← defaultSemi t
  take (bindName (collection k) ++ [.word "loc",.dot,.word k.method,.lp,.rp,.semi] ++ same ++
    [.word "loc",.dot,.word k.name,.comma]) t

def first (k : K) : Words :=
  [.comma,message k.name,.rp,.semi] ++ call "compareArray" ++ [.word (collection k),.comma,.lb]

def last (name : String) : Words :=
  [.rb,.comma,message name,.rp,.semi,.rc]

def empty (k : K) (tags : List Text) (ts : Tokens) : Option Program := do
  let ⟨.str a,_⟩::t ← body k (← take (each "locale" "locales") ts) | none
  let ⟨.str b,_⟩::t ← take (first k) t | none
  let [] ← take (last (collection k)) t | none
  return .empty k tags a b

def interpolate (k : K) : Words :=
  let tag := template ("${language}-u-" ++ k.key ++ "-${extension}")
  if k = .numbering then
    [.word "extension",.word "#?",tag,.colon,template "${language}-u-nu"]
  else [tag]

def grid (k : K) (ts : Tokens) : Option Program := do
  let (tags,t) ← strings 4 (← take (declaration "languages") ts)
  let (ext,t) ← strings 26 (← take ([.semi] ++ declaration "extensions") t)
  let t ← take ([.semi] ++ each "language" "languages" ++ each "extension" "extensions" ++
    bindName "locale" ++ interpolate k ++ [.semi]) t
  let t ← body k t
  let name := if k = .collation then k.name else collection k
  let [] ← take ([.word "extension"] ++ first k ++ [.word "extension"] ++ last name ++ [.rc]) t
    | none
  return .grid k tags ext

def compare (tag : Words) (description : Words) : Words :=
  call "compareArray" ++ construct ++ tag ++ [.rp,.dot,.word "getCollations",.lp,.rp,
    .comma,.lb,.word "collation",.rb,.comma] ++ description ++ [.rp,.semi]

def alternatives (ts : Tokens) : Option Program := do
  let (xs,t) ← pairs 7 (← take [.word "var",.word "testCases",.eq,.lb] ts)
  let t ← take [.semi,.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "#<",.word "testCases",.dot,.word "length",.semi,.word "i",.increment,
    .rp,.lc] t
  let item (name : String) (n : Nat) : Words :=
    [.word "var",.word name,.eq,.word "testCases",.lb,.word "i",.rb,.lb,.number n,.rb,.semi]
  let t ← take (item "baseName" 0 ++ item "collation" 1 ++ [.word "var",.word "fullTag",.eq,
    .word "baseName",.plus,.str (ascii "-u-co-"),.plus,.word "collation",.semi]) t
  let t ← take (compare [.word "fullTag"] [.str (ascii "getCollations() for "),.plus,
    .word "fullTag",.plus,.str (ascii " returns only "),.plus,.word "collation"]) t
  let t ← take (compare [.word "baseName",.comma,.lc,.word "collation",.colon,
    .word "collation",.rc] [.str (ascii "getCollations() for "),.plus,.word "baseName",.plus,
     .str (ascii " with { collation: "),.plus,.word "collation",.plus,
     .str (ascii " } returns only "),.plus,.word "collation"]) t
  let [] ← take [.rc] t | none
  return .alternatives xs

end Read
end JsProof.Test262.IntlKeyword
