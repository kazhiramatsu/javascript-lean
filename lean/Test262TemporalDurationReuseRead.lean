import Test262TemporalDurationReuseLex

/-!
Parse separate object declarations, followed by groups of fresh duration constructions and their assertion calls. A lookup must resolve the exact identifier used in the source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationReuse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalRelations (Bound Declare Initialized Pending)
open TopLevel (Env)
open TemporalFieldCopy (Bag Stored Collected Changed Receiver Home build order realm site change)
open TemporalLex (Reader word take)
open TemporalFieldCopy.Read (beginHelper arguments)

namespace Read

def entries (acc : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    let (v,t) ← TemporalText.Read.expected (← take [.colon] t)
    let xs := (k,v)::acc
    if let some t := take [.rc] t then return (xs,t)
    if let some t := take [.comma,.rc] t then return (xs,t)
    entries xs n (← take [.comma] t)

def defs : Nat → Reader (List Definition)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← TemporalFieldCopy.Read.identifier (← take [.word "const"] ts)
    if let some t := take [.lc] t then
      let (xs,t) ← entries [] 16 t
      let (ds,t) ← defs n (← take [.semi] t)
      return (⟨name,xs⟩::ds,t)
    return ([],ts)

def updates (name : String) : Nat → Reader (List Update)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some (fn,t) := beginHelper ts then
      let (arg,t) ← word (← take [.word name,.dot,.word "with",.lp] t)
      let (args,t) ← arguments fn (← take [.rp] t)
      let (qs,t) ← updates name n t
      return (⟨arg,fn,args⟩::qs,t)
    return ([],ts)

def blocks (g : Family) : Nat → Tokens → Option (List Block)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (name,t) ← TemporalFieldCopy.Read.identifier (← take [.word "const"] ts)
    let (input,t) ← TemporalConstruct.construct t
    guard (input.family = g)
    let (qs,t) ← updates name 24 (← take [.semi] t)
    return ⟨name,input.args,qs⟩ :: (← blocks g n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (ds,t) ← Read.defs 24 ts
  return ⟨.duration,ds,← Read.blocks .duration 24 t⟩

end JsProof.Test262.TemporalDurationReuse
