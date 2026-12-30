import Test262IntlLanguageTagsLex
import Test262IntlOrderSyntax

/-!
Parse indexed access, for-of and classic forEach callback forms. The
constructor, helper, bound index, literal table, per-row argument and
expected error are all part of the accepted syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects


namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (ascii)
open IntlReject.Read (endBody throws)
open IntlOrder.Read (labels)

def direct (name : String) (t : Tokens) : Option Program := do
  let helper := name == "invalidTag"
  let (source,t) ← if helper then do
      let t ← endBody (← take [.str (ascii "en"),.comma,.word "null"]
        (← ctor "TypeError" (← prefixLocale t)))
      let t ← take [.rp] t
      let t ← match t with
        | ⟨.semi,_⟩::ts => some ts
        | ⟨.word "for",true⟩::ts => some (⟨.word "for",true⟩::ts)
        | _ => none
      pure (Program.localeTable,t)
    else do
      let (tags,t) ← labels (← take [.word "const",.word "invalidLanguageTags",.eq,.lb] t)
      pure (Program.localeList tags,← take [.semi] t)
  let t ← take [.word "for",.lp,.word "const",.word name,.word "of"] t
  let t ← if helper then take [.word "getInvalidLanguageTags",.lp,.rp] t
    else take [.word "invalidLanguageTags"] t
  let t ← ctor "RangeError" (← take [.rp,.lc] t)
  let t ← endBody (← take [.word name] t)
  let [] ← take [.comma,.word "#substitution",.word name,.rp,.semi,.rc] t | none
  return source

def declared (ts : Tokens) : Option Tokens :=
  take [.word "var",.word "invalidLanguageTags",.eq] ts

def canonical (ts : Tokens) : Option Program := do
  let t ← take [.word "getInvalidLanguageTags",.lp,.rp,.semi,.word "for",.lp,.word "var",.word "i",
    .eq,.number 0,.semi,.word "i",.word "#lt",.word "invalidLanguageTags",.dot,.word "length",
    .semi,.increment,.word "i",.rp,.lc] (← declared ts)
  let t ← take [.word "var",.word "invalidTag",.eq,.word "invalidLanguageTags",.lb,.word "i",
    .rb,.semi] t
  let t ← endBody (← take [.word "Intl",.dot,.word "getCanonicalLocales",.lp,.word "invalidTag"]
    (← throws "RangeError" t))
  let ⟨.comma,_⟩::⟨.str _,_⟩::t := t | none
  let [] ← take [.plus,.word "invalidTag",.rp,.semi,.rc] t | none
  return .canonical

def roster (ts : Tokens) : Option Program := do
  let t ← declared ts
  let (items,t) ← match t with
    | ⟨.lb,_⟩::t => do
      let (xs,t) ← labels t
      pure (some xs,t)
    | _ => do
      pure (none,← take [.word "getInvalidLanguageTags",.lp,.rp] t)
  let t ← take [.semi,.word "testWithIntlConstructors",.lp,.word "function",.lp,.word "Constructor",
    .rp,.lc,.word "invalidLanguageTags",.dot,.word "forEach",.lp,.word "function",.lp,
    .word "tag",.rp,.lc] t
  let t ← endBody (← take [.word "var",.word "obj",.eq,.word "new",.word "Constructor",.lp,
    .lb,.word "tag",.rb] (← throws "RangeError" t))
  let ⟨.comma,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::⟨.word "tag",_⟩::⟨.plus,_⟩::⟨.str _,_⟩::t := t | none
  let [] ← take [.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi] t | none
  return .roster items

end Read

def parse (ts : Tokens) : Option Program :=
  Read.localeTypes ts <|> Read.display ts <|> Read.direct "invalidTag" ts <|>
    Read.direct "langtag" ts <|> Read.canonical ts <|> Read.roster ts
end JsProof.Test262.IntlLanguageTags
