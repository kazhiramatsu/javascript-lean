import Test262OperatorClockUTC
import Test262OperatorBoxesLex

/-!
Read a sequence of complete closed comparisons. Each operand and its diagnostic use an existing date binding. The explicit word and plus tokens prevent any implicit date arithmetic or use of unrelated time snapshots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorClock
set_option maxHeartbeats 1800000
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key str flag num ascii)
open BinaryScript (Call State World record)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start textToken)

abbrev lex := OperatorBoxes.lex
namespace Read

def operand : Tokens → Option (Option Atom × Tokens)
  | ⟨.word "date",_⟩::ts => some (none,ts)
  | ⟨.number 0,_⟩::ts => some (some .zero,ts)
  | ⟨.word "true",_⟩::ts => some (some (.truth true),ts)
  | ⟨.word "false",_⟩::ts => some (some (.truth false),ts)
  | ts => do pure (some .ordinary,← take [.word "new",.word "Object",.lp,.rp] ts)

def sum (ts : Tokens) : Option (Option Atom × Tokens) := do
  operand (← take [.word "date",.plus] ts)

def call (ts : Tokens) := take [.word "date",.dot,.word "toString",.lp,.rp] ts

def compare (option : Option Atom) (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.plus] (← call (← take [.word "!=="] ts))
  match option with
  | none => pure (.twice,← call t)
  | some a =>
    let (s,t) ← textToken t
    pure (.suffix a s,t)

def trial (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp,.number 0,.rp,.semi] ts
  let (a,t) ← sum (← take [.word "if",.lp] t)
  let (r,t) ← compare a t
  let t ← start "throw" (← take [.rp,.lc] t)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  let (_,t) ← sum (← take [.plus,.lp] t)
  pure (r,← take [.rp,.rp,.semi,.rc] t)

def rest : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← trial t
    pure (r::(← rest n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (r,t) ← Read.trial ts
  pure (r::(← Read.rest 11 t))

end JsProof.Test262.OperatorClock
