import Test262DateRoundTripRun
import Test262DateCoercionRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateRoundTrip
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName endAssert)

abbrev lexAll := DateCoercion.lexAll

def method : String → Option Format
  | "toString" => some .localText
  | "toUTCString" => some .universal
  | "toISOString" => some .iso
  | _ => none

def row (x : String) : Reader Row := fun ts => do
  let (relation,t) ← word (← take [.word "assert",.dot] ts)
  guard (relation == "sameValue" || relation == "notSameValue")
  let t ← take [.lp,.word x,.dot,.word "valueOf",.lp,.rp,.comma,
    .word "Date",.dot,.word "parse",.lp,.word x,.dot] t
  let (name,t) ← word t
  return (⟨← method name,relation == "sameValue"⟩,← endAssert (← take [.lp,.rp,.rp] t))

def rows (x : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← row x ts
    return a::(← rows x n t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "const"] ts)
  guard (!DateCoercion.reserved.contains x)
  let t ← take [.eq,.word "new",.word "Date",.lp,.number 0,.rp,.semi] t
  guard (!t.isEmpty)
  rows x 6 t

end JsProof.Test262.DateRoundTrip
