import Test262DateNoSlotRun
import Test262DateUtcRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateNoSlot
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take Reader word)
open EnumerateOwnFlag (localName text endAssert)
open GeneratorMeta (V)

abbrev lexAll := DateUtc.lexAll

def saved : Reader (Option (String × Values.Text)) := fun ts => do
  let some t := take [.word "var"] ts | return (none,ts)
  let (name,t) ← localName t
  guard (!["Date","TypeError","RangeError","String","undefined","arguments","eval"].contains name)
  let (s,t) ← text (← take [.eq,.word "new",.word "String",.lp] t)
  return (some (name,s),← take [.rp,.semi] t)

def method : Reader Method
  | ⟨.word "getTime",_⟩::t => some (.time,t)
  | ⟨.word "setFullYear",_⟩::t => some (.year,t)
  | ⟨.word "toISOString",_⟩::t => some (.iso,t)
  | ⟨.word "toString",_⟩::t => some (.text,t)
  | _ => none

def input (x : Option String) : Reader DateBrand.Receiver
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.plain,t)
  | ⟨.lb,_⟩::⟨.rb,_⟩::t => some (.array,t)
  | ⟨.word "undefined",_⟩::t => some (.scalar .undef,t)
  | ⟨.word "null",_⟩::t => some (.scalar .null,t)
  | ⟨.number n,_⟩::t => some (.scalar (.number (.ofNat n)),t)
  | ⟨.str s,_⟩::t => some (.scalar (.text s),t)
  | ⟨.word y,_⟩::t => if x = some y then some (.saved,t) else none
  | _ => none

def borrowed (x : Option String) : Reader (Option DateBrand.Receiver) := fun ts => do
  if let some t := take [.dot,.word "call",.lp] ts then
    let (v,t) ← input x t
    return (some v,t)
  return (none,← take [.lp] ts)

def args (borrowed : Bool) : Reader (List V) := fun ts => do
  if let some t := take [.rp] ts then return ([],t)
  let t ← if borrowed then take [.comma] ts else some ts
  let ⟨.number n,_⟩::t := t | none
  return ([.primitive (.number (.ofNat n))],← take [.rp] t)

def callback : Reader Bool := fun ts => do
  if let some t := take [.word "function",.lp,.rp,.lc] ts then return (false,t)
  let ⟨.arrow,false⟩::t ← take [.lp,.rp] ts | none
  return (true,t)

def rows (x : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
    guard (err == "TypeError" || err == "RangeError")
    let (arrow,t) ← callback (← take [.comma] t)
    let (m,t) ← method (← take [.word "Date",.dot,.word "prototype",.dot] t)
    let (receiver,t) ← borrowed x t
    let (params,t) ← args receiver.isSome t
    let t ← if arrow then some t else take [.semi,.rc] t
    let later ← rows x fuel (← endAssert t)
    return ⟨m,receiver,params,err == "TypeError"⟩::later

def parse (ts : Tokens) : Option Program := do
  let (alias,t) ← saved ts
  let calls ← rows (alias.map Prod.fst) 16 t
  guard (!calls.isEmpty)
  return ⟨alias.map Prod.snd,calls⟩

end JsProof.Test262.DateNoSlot
