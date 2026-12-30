import Test262ShadowWrapObserve

/-!
Parse complete inner programs including abrupt metadata reads and proxy traps.
The shorthand accessor omits both flags, preserving the existing attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted)

abbrev lex := ShadowEval.lex

theorem abbreviated_getter (k : Field) :
    alter k.key {getter:=some (some getter)} = build (.getter k none) := by
  cases k <;> rfl

def readKey (ts : Tokens) : Option (Field × Tokens) := do
  let (k,t) ← string ts
  if k = ascii "name" then some (.name,t)
  else if k = ascii "length" then some (.length,t)
  else none

def readValue : Tokens → Option (V × Tokens)
  | ⟨.str x,_⟩::t => some (.primitive (.text x),t)
  | ⟨.word "Infinity",_⟩::t => some (.primitive (.number .posInfinity),t)
  | ⟨.number n,_⟩::t => if n ≤ 2 then some (num n,t) else none
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.primitive (.number .negInfinity),t)
  | ⟨.minus,_⟩::⟨.number 1,_⟩::t => some (.primitive (.number (.ofInt (-1))),t)
  | _ => none

def zeroArrow (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩::t ← take [.lp,.rp] ts | none
  return t

def throwBody (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.lc,.word "throw"] ts | none
  let t ← take [.word "Error",.lp] t
  let t := match t with | ⟨.str _,_⟩::u => u | u => u
  take [.rp,.semi,.rc] t

def descriptor (ts : Tokens) : Option (Field × Tokens) := do
  let (k,t) ← readKey (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "fn",.comma] ts)
  return (k,← take [.comma,.lc] t)

def attributes : List Lexeme :=
  [.comma,.word "enumerable",.colon,.word "false",.comma,.word "configurable",
    .colon,.word "true",.comma]

def done (ts : Tokens) : Option Unit := do
  let [] ← take [.rc,.rp,.semi,.word "fn",.semi] ts | none

def fullGetter (ts : Tokens) : Option Edit := do
  let (k,t) ← descriptor ts
  let t ← zeroArrow (← take [.word "get",.colon] t)
  let (value,t) ← match t with
    | ⟨.lc,_⟩::_ => do pure (none,← throwBody t)
    | _ => do
      let (v,u) ← readValue t
      pure (some v,u)
  done (← take attributes t)
  return .getter k value

def thrownMethod (ts : Tokens) : Option Edit := do
  let t ← zeroArrow (← take [.word "const",.word "fn",.eq] ts)
  let (k,t) ← descriptor (← take [.lc,.rc,.semi] t)
  let t ← throwBody (← take [.word "get",.lp,.rp] t)
  done (← take [.comma] t)
  return .getter k none

def decl : List Lexeme :=
  [.word "function",.word "fn",.lp,.rp,.lc,.rc]

def readTarget (ts : Tokens) : Option Edit := do
  if let some [] := take [.word "function",.word "fn",.lp,.word "foo",.comma,
      .word "bar",.rp,.lc,.rc,.word "fn",.semi] ts then return .plain true
  if let some t := take decl ts then
    if let some [] := take [.word "fn",.semi] t then return .plain false
    if let some [] := take [.word "delete",.word "fn",.dot,.word "length",.semi,
        .word "fn",.semi] t then return .deleteLength
    return ← fullGetter t
  thrownMethod ts

def revocable (ts : Tokens) : Option Tokens := do
  let t ← zeroArrow (← take [.word "Proxy",.dot,.word "revocable",.lp] ts)
  take [.lc,.rc,.comma,.lc,.rc,.rp,.semi] t

def denial (ts : Tokens) : Option Claim := do
  if let some (.getter f none) := readTarget ts then return .getterError f
  if let some t := take [.word "const",.word "revocable",.eq] ts then
    let [] ← take [.word "revocable",.dot,.word "revoke",.lp,.rp,.semi,
      .word "revocable",.dot,.word "proxy",.semi] (← revocable t) | none
    return .revoked
  let t ← zeroArrow (← take [.word "const",.word "proxy",.eq,.word "new",.word "Proxy",.lp] ts)
  let t ← throwBody (← take [.lc,.rc,.comma,.lc,.word "getOwnPropertyDescriptor",.lp,
    .word "target",.comma,.word "key",.rp] t)
  let [] ← take [.comma,.rc,.rp,.semi,.word "proxy",.semi] t | none
  return .trapped

end JsProof.Test262.ShadowWrap
