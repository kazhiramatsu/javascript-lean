import Test262FunctionConsistencyRun
import Test262EnumerateOwnFlagRead

/-! Read the direct or one-frame relay call and the complete guarded
assertion. All four descriptor operations refer to one key and target.
The two return productions prohibit an intervening line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.FunctionConsistency
open Values
open EnumerateOwnFlag (localName text endAssert)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader)

abbrev lexAll := ProtoRealm.lexAll

def reflect (t : Tokens) : Option Tokens :=
  take [.word "Reflect",.dot,.word "getOwnPropertyDescriptor",.lp] t

def enter (ts : Tokens) : Option (String × Tokens) := do
  let (f,t) ← localName (← take [.word "function"] ts)
  let t ← take [.lp,.rp,.lc,.word "return"] t
  let ⟨_,false⟩::_ := t | none
  return (f,t)

def relay (f : String) (ts : Tokens) : Option (String × Call × Tokens) := do
  if let some (g,t) := enter ts then
    guard (f != g)
    return (g,.relay,← take [.word f,.lp,.rp,.semi,.rc] t)
  return (f,.direct,ts)

def defineCall (f : String) (k : Text) :=
  take [.word "Reflect",.dot,.word "defineProperty",.lp,.word f,.comma,.str k,.comma,.lc,
    .word "writable",.colon,.word "false",.comma,.word "configurable",.colon,
    .word "false",.rc,.rp]

def snapshot (f : String) (k : Text) (ts : Tokens) : Option (String × Tokens) := do
  let (d,t) ← localName (← take [.word "var"] ts)
  let t ← reflect (← take [.eq] t)
  return (d,← take [.word f,.comma,.str k,.rp,.semi] t)

def condition (d : String) :=
  take [.word "if",.lp,.word d,.both,.word d,.dot,.word "configurable",.same,
    .word "false",.both,.word d,.dot,.word "writable",.same,.word "false",.rp,.lc]

def slot : Reader Read
  | ⟨.word "value",_⟩::t => some (.value,t)
  | ⟨.word "configurable",_⟩::t => some (.configurable,t)
  | ⟨.word "writable",_⟩::t => some (.writable,t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← enter ts
  let (k,t) ← text (← take [.word f,.comma] (← reflect t))
  let (g,route,t) ← relay f (← take [.rp,.semi,.rc] t)
  let (a,t) ← snapshot f k (← take [.semi] (← defineCall f k t))
  let (b,t) ← localName (← take [.word "var"] (← condition a t))
  guard (a != b && a != f && a != g && b != f && b != g)
  let t ← take [.eq,.word g,.lp,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp] t
  let (left,t) ← slot (← take [.word a,.dot] t)
  let (right,t) ← slot (← take [.comma,.word b,.dot] t)
  let [] ← take [.rc] (← endAssert t) | none
  return ⟨k,route,left,right⟩

end JsProof.Test262.FunctionConsistency
