import Test262ClassForbiddenSyntax

/-!
Read every binding and every reference in the helper and the observed
method body. A newline after return or before postfix ++ is significant.
The two conditionals test the same descriptor snapshot.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

namespace Read

abbrev Parse (α : Type) := Tokens → Option (α × Tokens)

def eat (k : Tag) : Tokens → Option Tokens
  | ⟨.regular t,_⟩::ts => if k = t then some ts else none
  | _ => none

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | t::tags,ts => do take tags (← eat t ts)

def inlineToken : Tokens → Option Tokens
  | ⟨t,false⟩::ts => some (⟨t,false⟩::ts)
  | _ => none

def word : Parse String
  | ⟨.regular (.word x),_⟩::ts => some (x,ts)
  | _ => none

def flag : Parse Bool
  | ⟨.regular (.word "true"),_⟩::ts => some (true,ts)
  | ⟨.regular (.word "false"),_⟩::ts => some (false,ts)
  | _ => none

def nat : Parse Nat
  | ⟨.regular (.number n),_⟩::ts => some (n,ts)
  | _ => none

def literal (s : String) : Tag := .str ((bytes s).map Char.toNat)

def key (ts : Tokens) : Option (RestrictedKey × Tokens) := do
  if let some more := eat (literal "caller") ts then return (.caller,more)
  return (.arguments,← eat (literal "arguments") ts)

def message : Tokens → Option Tokens
  | ⟨.regular .comma,_⟩::⟨.regular (.str _),_⟩::ts
  | ⟨.regular .comma,_⟩::⟨.directive,_⟩::ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let (sentinel,ts) ← word (← eat (.word "var") ts)
  let (helper,ts) ← word (← take [.eq,.word "Symbol",.lp,.rp,.semi,.word "function"] ts)
  let ts ← take [.lp,.rp,.lc,.word "return"] ts
  let ⟨.question,_⟩::ts ← take
    [.word helper,.dot,.word "hasOwnProperty",.lp,literal "caller",.rp]
    (← inlineToken ts) | none
  let ts ← take [.word helper,.dot,.word "caller",.colon,.word sentinel,.semi,.rc] ts
  return (⟨sentinel,helper⟩,ts)

def direct (keyName : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (k,ts) ← key (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "this",.dot,.word keyName,.dot,.word "hasOwnProperty",.lp] ts)
  let (expected,ts) ← flag (← take [.rp,.comma] ts)
  return (.direct k expected,← message ts)

def conditional (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (enabled,ts) ← flag (← take [.word "if",.lp,.word name,.both,.word name,
    .dot,.word "configurable",.both] ts)
  return (enabled,← take [.rp,.lc] ts)

def revision (ts : Tokens) : Option (Change × Tokens) := do
  let ts ← eat .lc ts
  if let some tail := eat .rc ts then return (.leave,tail)
  if let some more := take [.word "value",.colon] ts then
    let (n,tail) ← nat more
    return (.value n,← eat .rc tail)
  let tail ← take [.word "get",.lp,.rp,.lc,.word "return"] ts
  let (n,tail) ← nat (← inlineToken tail)
  return (.getter n,← take [.rc,.rc] ((eat .semi tail).getD tail))

def indirect (start : Setup) (keyName : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (descriptor,ts) ← word (← eat (.word "let") ts)
  let ts ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word start.helper,.comma,literal "caller",.rp,.semi] ts
  let (enabled,ts) ← conditional descriptor ts
  let (change,ts) ← revision (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word start.helper,.comma,literal "caller",.comma] ts)
  let (result,ts) ← word (← take [.rp,.semi,.rc,.word "var"] ts)
  let ts ← take [.eq,.word start.helper,.lp,.rp,.semi] ts
  let (verify,ts) ← conditional descriptor ts
  let (expected,ts) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word result,.comma] ts)
  let ⟨.different,_⟩::ts ← take [.rc,.word "if",.lp,.word result] (← message ts) | none
  let ts ← take [.word start.sentinel,.rp,.lc,.word "assert",.dot,.word "notSameValue",
    .lp,.word result,.comma,.word "this",.dot,.word keyName] ts
  let b := Indirect.mk start descriptor result enabled change verify expected
  return (.indirect b,← eat .rc (← message ts))

end Read
end JsProof.Test262.Classes.Restricted
