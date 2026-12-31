import Test262IntlCollatorKeysUsage

/-!
Cover one and two constructed Collators. Preserve constructor order,
both result receivers and the exact order of locale and collation reads.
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

def make (name : String) (ts : Tokens) : Option (Request × Tokens) := do
  let (q,ts) ← text (← take ([.word "var",.word name,.eq] ++ construct) ts)
  return (← input .co q,← take [.rp,.semi] ts)

def get (name target : String) : Words :=
  [.word "var",.word name,.eq] ++ resolve target ++ [.semi]

def privateUse (ts : Tokens) : Option Program := do
  let (r,t) ← make "c" ts
  let (expected,t) ← text (← take (get "resolved" "c" ++ same ++
    [.word "resolved",.dot,.word "collation",.comma]) t)
  let [] ← take [.rp,.semi] t | none
  return .plain r expected

def both (name : String) : Words := same ++
  [.word "resolvedActual",.dot,.word name,.comma,.word "resolvedExpected",.dot,.word name,.rp,.semi]

def attr (ts : Tokens) : Option Program := do
  let (a,t) ← make "colExpected" ts
  let (b,t) ← make "colActual" t
  let t ← take (get "resolvedExpected" "colExpected" ++ get "resolvedActual" "colActual") t
  let [] ← take (both "locale" ++ both "collation") t | none
  return .pair b a

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "c",_⟩::_) => privateUse ts
  | ts@(⟨.word "var",_⟩::⟨.word "colExpected",_⟩::_) => attr ts
  | ts@(⟨.word "function",_⟩::_) => probes ts
  | ts => matrix ts

end JsProof.Test262.IntlCollatorKeys
