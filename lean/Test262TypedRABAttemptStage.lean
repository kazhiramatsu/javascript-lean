import Test262TypedRABAttempt

/-!
Replay the prologue, two complete callback invocations with their
assertion groups and the closing helper arguments. Each cut is after
a semicolon and requires a line feed. Scope and declared parameter
layout must agree across all parts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Staged
open IteratorAttempt (Attempt Assertions)
open IteratorFragments (Spells Chunk)

inductive Item where
  | setup (s : Setup)
  | call (grow : Bool) (a : Attempt)
  | observe (checks : Assertions)
  | endCall
  deriving Lean.ToExpr

def read (l : Layout) (s : String) : Option Item := do
  let .ok ts := lexAll s | none
  if let some (q,[]) := Read.setup ts then
    guard (q.layout = l)
    return .setup q
  if let some (a,[]) := Read.attempt l false ts then return .call false a
  if let some (a,[]) := Read.attempt l true ts then return .call true a
  if let some (o,[]) := Read.assertions l ts then return .observe o
  let [] ← Read.closing ts | none
  return .endCall

def assemble : List Item → Option Program
  | [.setup s,.call false a,.observe x,.call true b,.observe y,.endCall] =>
    some ⟨s,⟨a,x⟩,⟨b,y⟩⟩
  | _ => none

structure Certificate (s : String) where
  layout : Layout
  tree : Chunk (read layout) true s
  program : Program
  parse : assemble tree.items = some program
  executed : program.both = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header source l items p, effective = script strict (header ++ source) ∧
    headerOK header = true ∧ Spells (read l) true items source ∧
    assemble items = some p ∧ Passed p

theorem passBoth {src header source : String} (cert : Certificate source)
    (bind : src = header ++ source) (comment : headerOK header = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,source,_,_,_,congrArg (script mode) bind,comment,cert.tree.source,
    cert.parse,check_iff.mp cert.executed⟩

end Staged
end JsProof.Test262.TypedRABAttempt
