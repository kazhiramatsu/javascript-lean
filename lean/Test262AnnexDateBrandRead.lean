import Test262AnnexDateBrandRun
import Test262DateNoSlotRead

/-! Match a single captured Date binding, a typeof assertion and the
complete list of call attempts. There are no user bindings in callbacks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateBrand
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open ProtoRealm.Read (take Reader word)
open EnumerateOwnFlag (text endAssert)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := DateNoSlot.lexAll

def method : String → Option Entry
  | "getYear" => some .readYear
  | "setYear" => some .writeYear
  | _ => none

def row (m : Entry) : Reader Row := fun ts => do
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (err == "TypeError" || err == "RangeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word m.name,
    .dot,.word "call",.lp] t
  let (self,t) ← DateNoSlot.input none t
  let (args,t) ← DateNoSlot.args true t
  return (⟨self,args,err == "TypeError"⟩,← endAssert (← take [.semi,.rc] t))

def rows (m : Entry) : Nat → Tokens → Option (List Row)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (x,t) ← row m ts
    return x :: (← rows m n t)

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "var"] ts)
  let m ← method name
  let t ← take [.eq,.word "Date",.dot,.word "prototype",.dot,.word m.name,.semi] t
  let (ty,t) ← text (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word m.name,.comma] t)
  let xs ← rows m 16 (← endAssert t)
  guard (!xs.isEmpty)
  return ⟨m,ty,xs⟩

end JsProof.Test262.AnnexDateBrand
