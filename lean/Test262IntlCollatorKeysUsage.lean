import Test262IntlCollatorKeysMatrix

/-!
Read the reusable checkCollation function as a complete sequence of
tokens. Only calls with literal inputs and arrays of string expectations
are accepted. Usage defaults only for an explicit undefined argument.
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

def str (s : String) := Lexeme.str (ascii s)

def functionBody : Words :=
  [.word "function",.word "checkCollation",.lp,.word "extensionCoValue",.comma,
    .word "usageValue",.comma,.word "expectedCollations",.comma,.word "expectedUsage",.rp,.lc,
    .word "var",.word "requestLocale",.eq,.word "extensionCoValue",.word "!==",.word "undefined",
    .word "?",str "de-DE-u-co-",.plus,.word "extensionCoValue",.colon,str "de-DE",.semi,
    .word "var",.word "options",.eq,.word "usageValue",.word "!==",.word "undefined",.word "?",
    .lc,.word "usage",.colon,.word "usageValue",.rc,.colon,.word "undefined",.semi,
    .word "var",.word "collator",.eq] ++ construct ++
  [.lb,.word "requestLocale",.rb,.comma,.word "options",.rp,.semi,
    .word "var",.word "collation",.eq] ++ resolve "collator" ++
  [.dot,.word "collation",.semi,.word "assert",.dot,.word "notSameValue",.lp,
    .word "expectedCollations",.dot,.word "indexOf",.lp,.word "collation",.rp,.comma,
    .minus,.number 1,.comma,.lp,.word "extensionCoValue",.same,.word "undefined",.word "?",
    str "Default collation",.colon,str "Collation for \"",.plus,.word "extensionCoValue",
    .rp,.plus,str "\" should be ",.plus,.word "expectedCollations",.dot,.word "join",
    .lp,str " or ",.rp,.plus,str ", but is ",.plus,.word "collation",.plus,str ".",.rp,.semi,
    .word "var",.word "usage",.eq] ++ resolve "collator" ++
  [.dot,.word "usage",.semi] ++ same ++
  [.word "usage",.comma,.word "expectedUsage",.comma,.lp,.word "usageValue",.same,.word "undefined",
    .word "?",str "Default usage",.colon,str "Usage",.rp,.plus,str " mismatch.",.rp,.semi,.rc]

def keyword : Reader Keyword
  | ⟨.word "undefined",_⟩::t => some (.omitted,t)
  | ⟨.str s,_⟩::t => do
    let k ← [Keyword.phone,.invalid,.standard,.search].find? (fun k => decide (k.ext = some s))
    return (k,t)
  | _ => none

def mode : Reader (Option Usage)
  | ⟨.word "undefined",_⟩::t => some (none,t)
  | ⟨.str s,_⟩::t => do
    let k ← [Usage.sort,.search].find? (fun k => decide (k.label = s))
    return (some k,t)
  | _ => none

def call (ts : Tokens) : Option (Probe × Tokens) := do
  let (k,t) ← keyword (← take [.word "checkCollation",.lp] ts)
  let (usage,t) ← mode (← take [.comma] t)
  let t ← take [.comma,.lb] t
  let (answers,t) ← rows text (t.length+1) t
  let (expected,t) ← text (← take [.comma] t)
  return (⟨k,usage,answers,expected⟩,← take [.rp,.semi] t)

def calls : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (p,ts) ← call ts
    return p::(← calls n ts)

def probes (ts : Tokens) : Option Program := do
  let ts ← take functionBody ts
  return .probes (← calls (ts.length+1) ts)

end JsProof.Test262.IntlCollatorKeys
