import Test262ClassFieldKeysSyntax
import Test262ClassStaticRead

/-!
Each check group tests three independently parsed names. No equality
between those occurrences is presumed. The compareArray call belongs
only to the array-logging grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

namespace Read
open ProtoRealm.Read (take Reader)
open ClassSchedule.Read (text scalar attributes classHead endClass)
open ObjectBox.Read (assertionEnd)

def absent (prototype : Bool) (t : Tokens) : Option (Label × Tokens) := do
  let t ← take [.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word "C"] t
  let t ← take (if prototype then [.dot,.word "prototype"] else []) t
  let (k,t) ← label (← take [.comma] t)
  return (k,← assertionEnd (← take [.rp] t))

def verify (t : Tokens) : Option (Probe × Tokens) := do
  let (onProto,t) ← absent true t
  let (onClass,t) ← absent false t
  let (onInst,t) ← label (← take [.word "verifyProperty",.lp,.word "c",.comma] t)
  let (v,t) ← scalar (← take [.comma,.lc,.word "value",.colon] t)
  return (⟨onProto,onClass,onInst,v⟩,← attributes t)

def checks : Nat → Reader (List Probe)
  | 0,_ => none
  | n+1,t => do
    if let some (probe,t) := verify t then
      let (rest,t) ← checks n t
      return (probe::rest,t)
    return ([],t)

def finish : Setup → Tokens → Option (Option (List Text))
  | .convert ..,[] => some none
  | .log _,t => do
    let (xs,t) ← ClassStatic.Read.names 12 (← take [.word "assert",.dot,.word "compareArray",
      .lp,.word "x",.comma,.lb] t)
    let [] ← take [.rp,.semi] t | none
    return some xs
  | _,_ => none
end Read

def parse (t : Tokens) : Option Program := do
  let (initial,t) ← Read.setup t
  let ("C",expression,t) ← ClassSchedule.Read.classHead t | none
  let (items,t) ← Read.fields 12 (← ProtoRealm.Read.take [.lc] t)
  guard (!items.isEmpty)
  let t ← ClassSchedule.Read.endClass expression t
  let (probes,t) ← Read.checks 12 (← ProtoRealm.Read.take [.word "var",.word "c",.eq,
    .word "new",.word "C",.lp,.rp,.semi] t)
  guard (!probes.isEmpty)
  return ⟨initial,expression,items,probes,← Read.finish initial t⟩
end JsProof.Test262.ClassFieldKeys
