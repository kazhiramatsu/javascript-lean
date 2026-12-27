import Test262Compound
import Test262FunctionMetadataCreate

/-!
Logical assignment to a mutable identifier with an anonymous RHS. The observed
name comes from a separate expression after the statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator)
abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Kind where
  | arrow | regular | classValue
  deriving Repr, Lean.ToExpr

structure Program where
  x : String
  initial : Datum
  op : Operator
  kind : Kind
  expected : Text
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def anonymous (t : Tokens) : Option (Kind × Tokens) := do
  if let some t := take [.word "class",.lc,.rc] t then return (.classValue,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] t then return (.regular,t)
  let t ← take [.lp,.rp] t
  sameLine t
  return (.arrow,← take [.arrow,.lc,.rc] t)

def assignment (x : String) (t : Tokens) : Option Program := do
  let (.primitive initial,t) ← literal (← take [.eq] t) | none
  let (op,t) ← Compound.Read.operator (← take [.semi,.word x] t)
  guard op.logical
  let (kind,t) ← anonymous t
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word x,.dot,.word "name",.comma] t
  let (.string expected,t) ← stringKey t | none
  let [] ← assertionEnd t | none
  return ⟨x,initial,op,kind,expected⟩
end Read

def parse (t : Tokens) : Option Program := do
  let (x,t) ← Compound.Read.binding (← ProtoRealm.Read.take [.word "var"] t)
  Read.assignment x t

theorem fresh {p : Program} {ts : Tokens} (ok : parse ts = some p) :
    Realm.scriptNames.contains p.x = false := by
  unfold parse at ok
  obtain ⟨_,_,step⟩ := unpack ok
  obtain ⟨⟨x,t⟩,declared,tail⟩ := unpack step
  have reserved := Compound.Read.binding_local declared
  change Read.assignment x t = some p at tail
  unfold Read.assignment at tail
  obtain ⟨_,_,tail⟩ := unpack tail
  obtain ⟨⟨v,_⟩,_,tail⟩ := unpack tail
  cases v <;> try cases tail
  obtain ⟨_,_,tail⟩ := unpack tail
  obtain ⟨⟨_,_⟩,_,tail⟩ := unpack tail
  obtain ⟨_,_,tail⟩ := unpack tail
  obtain ⟨⟨_,_⟩,_,tail⟩ := unpack tail
  obtain ⟨_,_,tail⟩ := unpack tail
  obtain ⟨⟨k,_⟩,_,tail⟩ := unpack tail
  cases k <;> try cases tail
  obtain ⟨rest,_,tail⟩ := unpack tail
  cases rest <;> cases tail
  exact reserved
end JsProof.Test262.CompoundName
