import Test262IteratorMembersRead

/-!
ECMA-262 (2026) §23.1.2.2. This profile only observes the intrinsic
function and constructor rejection. It never invokes Array.fromAsync.
The source consists of ordinary synchronous Script statements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAsyncMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open IteratorMembers (Field world asyncId Roots roots Reads arrayId)
abbrev Memory := World

abbrev Tokens := Lex.Tokens
def lexAll := IteratorMembers.lexAll

inductive Site where
  | entry
  | metadata (f : Field)
  deriving Repr, Lean.ToExpr

inductive Program where
  | property (s : Site) (q : Probe)
  | constructor
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .constructor => false
  | .property .. => true

namespace Read

def fn := take [.word "Array",.dot,.word "fromAsync"]

def property (ts : Tokens) : Option Program := do
  let t ← fn (← IteratorMembers.Read.verify ts)
  let (field,t) ← text (← take [.comma] t)
  let f ← IteratorMembers.Read.ofText field
  let (x,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
  return .property (.metadata f) (← flags (some x) (← take [.comma] t))

def typeOf (ts : Tokens) : Option Program := do
  let t ← fn (← take [.word "typeof"] (← checkStart ts))
  let t ← close (← take [.comma,.str (ascii "function")] t)
  let t ← take [.word "verifyProperty",.lp,.word "Array",.comma,.str (ascii "fromAsync"),
    .comma,.lc] t
  return .property .entry (← flags none t)

def constructor (ts : Tokens) : Option Program := do
  let t ← fn (← take [.word "assert",.lp,.bang,.word "isConstructor",.lp] ts)
  let t ← close (← take [.rp] t)
  let ⟨.word "=>",_,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] t | none
  let t ← fn (← take [.word "new"] t)
  let [] ← close (← take [.lp,.rp] t) | none
  return .constructor

end Read

def parse (ts : Tokens) : Option Program :=
  Read.property ts <|> Read.typeOf ts <|> Read.constructor ts
end JsProof.Test262.IteratorAsyncMeta
