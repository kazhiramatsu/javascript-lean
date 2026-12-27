import Test262AsyncGenEnterProgram
import Test262AsyncFromSyncSyntax

/-!
A complete Script reader for generator function declarations,
anonymous expressions and a single inspected indirect eval source.
Each replacement must have a matching subsequent assertion and message.
No iterator method is invoked. A line terminator between async and
function is forbidden, including a terminator within a comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight finish)
open GeneratorMeta (ascii)

abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll

def begin (ts : Tokens) : Option (Family × Tokens) := do
  match take [.word "async"] ts with
  | none => pure (.sync,ts)
  | some us => pure (.asyn,← tight us)

def timing (declaration : Bool) (ts : Tokens) : Option Program := do
  let ts ← if declaration then some ts else take [.word "var",.word "g",.eq] ts
  let (k,ts) ← begin ts
  let ts ← take [.word "function",.star] ts
  let ts ← if declaration then take [.word "g"] ts else some ts
  let ts ← take [.lp,.word "a",.eq,.lp,.word "g",.dot,.word "prototype",.eq,
    .word "null",.rp,.rp,.lc,.rc] ts
  let ts ← if declaration then some ts else finish ts
  let [] ← take [.word "var",.word "oldPrototype",.eq,.word "g",.dot,.word "prototype",.semi,
    .word "var",.word "it",.eq,.word "g",.lp,.rp,.semi,
    .word "assert",.dot,.word "notSameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "it",.rp,.comma,.word "oldPrototype",.rp,.semi] ts | none
  return .timing k declaration

def anonymous (ts : Tokens) : Option Tokens := do
  let (.asyn,ts) ← begin ts | none
  take [.word "function",.star,.lp,.rp,.lc,.rc] ts

def inner := "(0, async function* () {})"

def indirect (ts : Tokens) : Option Unit := do
  let [] ← take [.rp] (← anonymous (← take [.lp,.number 0,.comma] ts)) | none
  return ()

def indirectValid : Bool :=
  match lexAll inner with
  | .ok ts => (indirect ts).isSome
  | .error _ => false

def create (foreign : Bool) (ts : Tokens) : Option Tokens := do
  if foreign then
    guard indirectValid
    take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",
      .lp,.rp,.dot,.word "global",.semi,.word "var",.word "fn",.eq,.word "other",
      .dot,.word "eval",.lp,.str (ascii inner),.rp,.semi] ts
  else
    take [.semi] (← anonymous (← take [.word "var",.word "fn",.eq] ts))

def payload : Tokens → Option (Payload × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.symbol,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ⟨.number n,_⟩ :: ts => if n ≤ 1000 then some (.number n,ts) else none
  | _ => none

def probe (ts : Tokens) : Option (Payload × Tokens) := do
  let (v,ts) ← payload (← take [.word "fn",.dot,.word "prototype",.eq] ts)
  let ts ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "fn",.lp,.rp,.rp,.comma,.word "AsyncGeneratorPrototype",
    .comma,.str (ascii ("fn.prototype is " ++ v.label)),.rp,.semi] ts
  return (v,ts)

def rest : Nat → Tokens → Option (List Payload)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, t :: ts => do
    let (first,tail) ← probe (t :: ts)
    return first :: (← rest n tail)

def fallback (foreign : Bool) (ts : Tokens) : Option Program := do
  let ts ← create foreign ts
  let ts ← take [.word "var",.word "AsyncGeneratorPrototype",.eq,
    .word "Object",.dot,.word "getPrototypeOf",.lp,.word "fn",.dot,.word "prototype",
    .rp,.semi] ts
  let (x,ts) ← probe ts
  return .fallback foreign x (← rest ts.length ts)

def parse (ts : Tokens) : Option Program :=
  timing true ts <|> timing false ts <|> fallback false ts <|> fallback true ts

end JsProof.Test262.AsyncGenEnter
