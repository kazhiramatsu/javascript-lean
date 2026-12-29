import Test262NumericUnitsLex

/-!
The diagnostic branches are unreachable, but still parsed. In particular every throw must start its expression on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Test262.Runtime (Tokens)
open BufferSlots.Read (take)

namespace Read

def differences (left right : String) : Words :=
  [.word "if",.lp,.lp,.word left,.minus,.word right,.rp,.word "!==",
    .number (if left = "index" then 1 else 0),.rp,.lc]

def hex (side index : String) : Words :=
  [.word "var",.word side,.eq,.word "decimalToHexString",.lp,.word index,.rp,.semi]

def throwAt : Tokens → Option Tokens
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::⟨.word "Test262Error",_⟩::
    ⟨.lp,_⟩::⟨.str _,_⟩::⟨.plus,_⟩::ts => some ts
  | _ => none

def expression (name : String) : Tokens → Option Tokens
  | ⟨.word x,_⟩::⟨.plus,_⟩::⟨.str _,_⟩::ts => if x = name then some ts else none
  | _ => none

def message (two : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take (hex "hexP" "indexP") ts
  let ts ← take (if two then hex "hexO" "indexO" else []) ts
  let ts ← throwAt ts
  let ts ← if two then do take [.plus] (← expression "hexO" ts) else pure ts
  let ts ← expression "hexP" ts
  take [.rp,.semi,.rc] ts

def diagnostics (ts : Tokens) : Option Tokens := do
  let ts ← message true (← take (differences "indexP" "indexO") ts)
  message false (← take [.word "else",.lc] ts)

def increment (name : String) : Tokens → Option Tokens
  | ⟨.word x,_⟩::⟨.increment,false⟩::⟨.semi,_⟩::ts => if x = name then some ts else none
  | _ => none

def caught (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp,.word "indexO",.same,.number 0,.rp,.lc,.word "indexO",
    .eq,.word "index",.semi,.rc,.word "else",.lc] ts
  let ts ← diagnostics (← take (differences "index" "indexP") ts)
  let ts ← take [.word "indexO",.eq,.word "index",.semi,.rc,.rc,
    .word "indexP",.eq,.word "index",.semi] ts
  let ts ← increment "errorCount" ts
  let ts ← increment "count" (← take [.rc] ts)
  take [.rc,.rc] ts

def afterLoop (ts : Tokens) : Option Tokens := do
  let ts ← diagnostics (← take [.word "if",.lp,.word "errorCount",.word ">",.number 0,.rp,.lc] ts)
  let ts ← expression "errorCount" (← throwAt ts)
  let ts ← expression "count" (← take [.plus] ts)
  take [.rp,.semi,.rc] ts

end Read

abbrev Program := Kind

def parse (ts : Tokens) : Option Program := do
  let ts ← NumericSpaces.Read.post (← take Read.prefixTokens ts)
  let (k,ts) ← match take (Read.guardTokens .floating) ts with
    | some ts => pure (Kind.floating,ts)
    | none => do pure (Kind.integer,← take (Read.guardTokens .integer) ts)
  let ts ← Read.caught (← take (Read.invoke k) ts)
  let [] ← Read.afterLoop ts | none
  return k

end JsProof.Test262.NumericUnits
