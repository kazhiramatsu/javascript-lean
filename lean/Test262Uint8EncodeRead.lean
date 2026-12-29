import Test262Uint8EncodeProgram

/-!
Data-only option literals and direct assertions. Require bounded exact numeric values and a unique property entry per key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Encode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text
open Uint8Guard (Method Config Hook key)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read (Parts Parser take vector octet number text allocate same bind)
open Uint8Guard.Read (consume getter reset step raise empty)

namespace Read

def field : Parser Field
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.number n,_⟩::ts => if n < 2^53 then some (.num n,ts) else none
  | _ => none

def object (last : String) : Parser Fields := fun ts => do
  let ⟨.word k,_⟩::⟨.colon,_⟩::ts := ts | none
  let (v,ts) ← field ts
  if k = "alphabet" then
    match ts with
    | ⟨.rc,_⟩::rest => return (⟨v,.missing⟩,rest)
    | _ =>
      let (w,rest) ← field (← take [.comma,.word last,.colon] ts)
      return (⟨v,w⟩,← take [.rc] rest)
  else
    guard (k = last)
    return (⟨.missing,v⟩,← take [.rc] ts)

def inline (last : String) : Parser Options
  | ⟨.lc,_⟩::ts => do
    let (v,tail) ← object last ts
    return (some v,tail)
  | ts => some (none,ts)

def trailing : Parser Options
  | ⟨.comma,_⟩::⟨.lc,_⟩::ts => do
    let (v,tail) ← object "lastChunkHandling" ts
    return (some v,tail)
  | ts => some (none,ts)

def before : Parts := [.lp] ++ allocate
def after : Parts := [.rp,.rp,.dot,.word "toBase64",.lp]
def fail : Parts := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
  .comma,.word "function",.lp,.rp,.lc]
def close : Parts := [.rp,.semi,.rc,.rp,.semi]

def regular (failed : Bool) : Parser Probe := fun ts => do
  let (v,ts) ← vector (← take ((if failed then fail else same) ++ before) ts)
  let (opts,ts) ← inline "omitPadding" (← take after ts)
  if failed then
    return (literal v opts none,← take close ts)
  else
    let (s,ts) ← text (← take [.rp,.comma] ts)
    return (literal v opts (some s),← take [.rp,.semi] ts)

def rows : Nat → Parser (List Probe)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,ts => do
    let bad := match ts with
      | _::_::⟨.word "throws",_⟩::_ => true
      | _ => false
    let (x,rest) ← regular bad ts
    let (xs,rest) ← rows fuel rest
    return (x::xs,rest)

end Read

end JsProof.Test262.Uint8Encode
