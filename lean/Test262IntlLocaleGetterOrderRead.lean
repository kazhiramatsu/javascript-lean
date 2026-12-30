import Test262IntlLocaleGetterOrderRealm
import Test262IntlDateFractionSyntax
import Test262IntlResultOrderRead

/-!
Read the getter declaration order separately from the asserted sequence. The nine handleGet closures, tag method and boolean getter are distinct syntactic forms. Return restrictions are checked after lexing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleGetterOrder
open Values Objects


open Intl.LocaleGetterOrder (Slot)
open Intl.Options (ascii)
open IntlDateFraction (take immediate)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme
abbrev lexAll := IntlDateFraction.lexAll
abbrev Program := List Text

def push (what : Words) : Words :=
  [.word "order",.dot,.word "push",.lp] ++ what ++ [.rp,.semi]

def method : Words := [.word "toString",.lp,.rp,.lc]

def setup (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "const",.word "order",.eq,.lb,.rb,.semi,.word "function",
    .word "handleGet",.lp,.word "name",.comma,.word "value",.rp,.lc] ++
    push [.str (ascii "get "),.plus,.word "name"] ++ [.word "return"]) ts
  let t ← immediate ([.lc] ++ method ++ push [.str (ascii "toString "),.plus,.word "name"] ++
    [.word "return"]) t
  immediate [.word "value",.semi,.rc,.rc,.semi,.rc] t

def tagCall (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "new",.word "Intl",.dot,.word "Locale",.lp,.lc] ++ method ++
    push [.str (ascii "tag toString")] ++ [.word "return"]) ts
  immediate [.str (ascii "en"),.semi,.rc,.rc,.comma,.lc] t

def each (x : Slot) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "get",.word x.name,.lp,.rp,.lc] ts
  match x with
  | .numeric =>
    let t ← take (push [.str (ascii "get numeric")] ++ [.word "return"]) t
    immediate [.word "false",.semi,.rc,.comma] t
  | .field k =>
    let t ← take [.word "return"] t
    immediate [.word "handleGet",.lp,.str (ascii k.name),.comma,
      .str (ascii (answer x)),.rp,.semi,.rc,.comma] t

def group : List Slot → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,ts => each x ts >>= group xs

def parse (ts : Tokens) : Option Program := do
  let ts ← group declarations (← tagCall (← setup ts))
  let ⟨.str x,_⟩::tail ← take [.rc,.rp,.semi,.word "const",.word "expected_order",.eq,.lb] ts | none
  let (xs,t) ← IntlResultOrder.Read.additional tail
  let [] ← take [.semi,.word "assert",.dot,.word "compareArray",.lp,.word "order",.comma,
      .word "expected_order",.rp,.semi] t | none
  return x::xs

end JsProof.Test262.IntlLocaleGetterOrder
