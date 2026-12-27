import Test262AsyncSpreadData

/-!
The first yield has no operand. Each deeper yield has a restricted line boundary. The generator's syntactic depth must agree with the actual sequence of calls. Array elements are explicit primitive expressions. A trailing comma adds no hole.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread.Read
open Values (Datum)
open Destructuring.Read (take)
open AsyncDelegate (statementEnd)

def datum : Reader Datum
  | ⟨.number n,_⟩ :: t => some (.number (.ofNat n),t)
  | ⟨.str xs,_⟩ :: t => some (.text xs,t)
  | ⟨.word "true",_⟩ :: t => some (.flag true,t)
  | ⟨.word "false",_⟩ :: t => some (.flag false,t)
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.word "null",_⟩ :: t => some (.null,t)
  | _ => none

def key : Reader Key
  | ⟨.word "x",_⟩ :: t => some (.x,t)
  | ⟨.word "y",_⟩ :: t => some (.y,t)
  | _ => none

def field (ts : Tokens) : Option (Field × Tokens) := do
  let (name,t) ← key ts
  let (v,t) ← datum (← take [.colon] t)
  return (⟨name,v⟩,t)

def object (ts : Tokens) : Option (Field × Tokens) := do
  let (property,t) ← field (← take [.lc] ts)
  return (property,← take [.rc] t)

def items : Nat → Reader (List Datum)
  | _,⟨.rb,_⟩ :: t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← datum ts
    if let some tail := take [.rb] t then return ([v],tail)
    let (rest,t) ← items n (← take [.comma] t)
    return (v :: rest,t)

def array (ts : Tokens) : Option (List Datum × Tokens) := do items 12 (← take [.lb] ts)

def prefixArray (ts : Tokens) : Option (Option (List Datum × Bool) × Tokens) := do
  if let some t := take [.word "var",.word "arr",.eq] ts then
    let (xs,t) ← array t
    let t ← take [.semi] t
    let item := take [.word "var",.word "item",.semi] t
    return (some (xs,item.isSome),item.getD t)
  return (none,ts)

inductive Shape where
  | array (deep : Bool)
  | record (member : Field)

def nested : Tokens → Option Tokens
  | ⟨.word "yield",false⟩ :: tail => some tail
  | _ => none

def body (ts : Tokens) : Option (Shape × Tokens) := do
  let ts ← take [.word "yield"] ts
  let ⟨head,false⟩ :: tail := ts | none
  let t ← take [.word "...",.word "yield"] tail
  match head with
  | .lb =>
    let deep := nested t
    return (.array deep.isSome,← take [.rb,.semi] (deep.getD t))
  | .lc =>
    let (f,t) ← field (← take [.comma] t)
    let t ← nested (← take [.comma,.word "...",.word "yield"] t)
    let t := (take [.comma] t).getD t
    return (.record f,← take [.rc,.semi] t)
  | _ => none

def next := take [.word "iter",.dot,.word "next",.lp]

def argument (ts : Tokens) : Option (Field × Tokens) := do
  let (f,t) ← object (← next ts)
  return (f,← take [.rp,.semi] t)

def callback (ts : Tokens) : Option Tokens := do
  let t ← take [.word "item",.dot,.word "then",.lp,.lp,.lc,.word "done",.comma,
    .word "value",.rc,.rp] ts
  take [.lc] (← AsyncDelegate.arrow t)

def scene (arr : Option (List Datum × Bool)) (shape : Shape) (ts : Tokens) :
    Option (Scene × Tokens) := do
  let t ← next ts
  match arr,shape with
  | some (xs,false),.array false =>
    let t ← take [.word "false",.rp,.semi,.word "var",.word "item",.eq] t
    let t ← take [.word "arr",.rp,.semi] (← next t)
    return (.single xs,← callback t)
  | some (xs,true),.array true =>
    let t ← take [.word "false",.rp,.semi,.word "item",.eq] t
    let (ys,t) ← array (← next t)
    let t ← callback (← take [.rp,.semi] t)
    let t ← next (← take [.word "item",.eq] t)
    let t ← take [.word "value",.rp,.semi] t
    return (.multiple xs ys,← callback t)
  | none,.record f =>
    let (a,t) ← argument (← take [.rp,.semi] t)
    let (b,t) ← argument t
    let (c,t) ← argument (← take [.word "var",.word "item",.eq] t)
    return (.record f a b c,← callback t)
  | _,_ => none

end JsProof.Test262.AsyncSpread.Read
