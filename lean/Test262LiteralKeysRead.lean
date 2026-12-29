import Test262LiteralKeysYieldRead

/-!
A for initializer admits the in operator inside a computed key. The counter reader requires a complete sequence of paired index and value observations from zero. No statement can follow the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
namespace Read
open LiteralMethod.Read (take number result same close whole arrowless)

def hasKey (kind : String) (t : Tokens) : Option (Values.Text × Tokens) := do
  let (name,t) ← string (← take [.word "for",.lp,.word "obj",.eq,.lc,.word kind,.lb] t)
  pure (name,← take [.word "in",.word "empty",.rb,.lp] t)

def forBody := take [.semi,.rc,.rc,.semi,.semi,.rp,.lc]

def endBody (t : Tokens) : Option (Values.Text × Tokens) := do
  let t ← take [.semi,.word "break",.semi,.rc] t
  textEnd (← take [.word "value"] (← same t))

def hasKeys (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "empty",.eq,.word "Object",.dot,.word "create",.lp,.word "null",
    .rp,.semi,.word "var",.word "obj",.comma,.word "value",.semi] t
  let (getName,t) ← hasKey "get" t
  let (actual,t) ← string (← arrowless (← take [.rp,.lc] t))
  let t ← take [.word "value",.eq,.word "obj",.dot,.word "false"] (← forBody t)
  let (expected,t) ← endBody t
  let (setName,t) ← hasKey "set" t
  let t ← take [.word "param",.rp,.lc,.word "value",.eq,.word "param"] t
  let (written,t) ← string (← take [.word "obj",.dot,.word "false",.eq] (← forBody t))
  let (last,t) ← endBody t
  whole (.has getName setName actual expected written last) t

def converted (t : Tokens) : Option Program := do
  let (value,t) ← string (← take [.word "var",.word "value",.eq] t)
  let t ← take [.semi,.word "var",.word "key",.eq,.lc,.word "toString",.lp,.rp,.lc,.word "value",.eq] t
  let (newValue,t) ← string t
  let (name,t) ← string (← arrowless (← take [.semi] t))
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "obj",.eq,.lc,.lb,.word "key",.rb,.colon,
    .word "value",.rc,.semi] t
  let (expected,t) ← textEnd (← take [.word "obj",.dot,.word "p"] (← same t))
  whole (.convert value newValue name expected) t

def separator : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨k,true⟩::t => some (⟨k,true⟩::t)
  | _ => none

def fields : Nat → Tokens → Option (Nat × Tokens)
  | 0,_ => none
  | _+1,⟨.rc,_⟩::t => do pure (0,← separator t)
  | n+1,t => do
    let t ← take [.lb,.increment,.word "counter",.rb,.colon,.increment,.word "counter",.comma] t
    let (count,t) ← fields n t
    pure (count+1,t)

def index (n : Nat) := take [.word "keys",.lb,.number n,.rb]

def observations (n : Nat) : Nat → Tokens → Option (List Reading)
  | 0,t => whole [] t
  | m+1,t => do
    let (s,t) ← textEnd (← index n (← same t))
    let t ← index n (← take [.word "o",.lb] (← same t))
    let (v,t) ← result (← take [.rb] t)
    pure (⟨s,v⟩::(← observations (n+1) m t))

def counter (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "var",.word "counter",.eq] t)
  let (count,t) ← fields 9 (← take [.semi,.word "var",.word "o",.eq,.lc] t)
  guard (0 < count)
  let t ← take [.word "var",.word "keys",.eq,.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word "o",.rp,.semi] t
  let (want,t) ← result (← take [.word "keys",.dot,.word "length"] (← same t))
  pure (.counter n count want (← observations 0 count t))

end Read

def parse (t : Tokens) : Option Program :=
  match t with
  | ⟨.word "var",_⟩::⟨.word "empty",_⟩::_ => Read.hasKeys t
  | ⟨.word "var",_⟩::⟨.word "yieldSet",_⟩::_ => Read.accessorGen t
  | ⟨.word "var",_⟩::⟨.word "yield",_⟩::_ => Read.bound t
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::_ => Read.resumed t
  | ⟨.word "var",_⟩::⟨.word "counter",_⟩::_ => Read.counter t
  | ⟨.word "var",_⟩::⟨.word "value",_⟩::_ => Read.converted t
  | ⟨.word "function",_⟩::_ => Read.yielding t
  | ⟨.word "assert",_⟩::_ => Read.abrupt t
  | _ => none

end JsProof.Test262.LiteralKeys
