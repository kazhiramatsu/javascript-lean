import Test262NumberFormatRead

/-!
The two accepted try/catch shapes either propagate an unexpected
failure as a Test262Error or require the right-hand side to throw a
RangeError. Evaluation of an unbound name on the left creates a
reference only. No write or subsequent throw is reached on that path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

namespace Read

def declaration : Reader Command := fun t => do
  if let some (m,t) := aliasMethod t then
    let t ← take [.eq,.word "Number",.dot,.word "prototype",.dot,.word m.label] t
    return (.alias m,t)
  if let some t := take [.word "calls",.eq,.decimal 0] t then
    return (.init "calls" (.value (.number .posZero)),t)
  let (x,t) ← word t
  guard (allowed x)
  let t ← take [.eq] t
  if let some t := take [.word "new",.word "N",.lp] t then
    guard (x == "n")
    let (x,t) ← number t
    return (.derived x,← take [.rp] t)
  let (item,t) ← input t
  return (.init x item,t)

def guardedTry : Reader Command := fun t => do
  let t ← take [.word "try",.lc] t
  if let some (cmd,t) := same t then
    let (_,t) ← text (← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
      .word "throw",.word "new",.word "Test262Error",.lp] t)
    return (cmd,← take [.plus,.word "e",.rp,.semi,.rc] t)
  let (req,t) ← request (← take [.word "s",.eq] t)
  let (_,t) ← text (← take [.semi,.word "throw",.word "new",.word "Test262Error",.lp] t)
  let t ← take [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "assert",
    .lp,.word "e",.word "instanceof",.word "RangeError"] t
  return (.test req .caught,← take [.semi,.rc] (← label t))

def ordinary : Reader Command := fun t => do
  if let some t := take [.word "var"] t then return ← declaration t
  if let some t := take [.word "calls",.eq,.decimal 0] t then return (.reset,t)
  same t <|> throws t

def command : Reader Command := fun t => do
  if let some result := guardedTry t then return result
  let (cmd,rest) ← ordinary t
  if rest.isEmpty then return (cmd,[])
  return (cmd,← take [.semi] rest)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd::(← commands n t)

end Read

def parse (t : Tokens) : Option Program := do
  let cls := Read.take [.word "class",.word "N",.word "extends",.word "Number",.lc,.rc] t
  let cmds ← Read.commands 96 (cls.getD t)
  guard (cmds.any Command.observes)
  return ⟨cls.isSome,cmds⟩
end JsProof.Test262.NumberFormat
