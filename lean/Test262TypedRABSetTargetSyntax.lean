import Test262TypedRABBatchSyntax

/-!
Check the plain loop, dense literals, the sole permitted trap body
and the two arities of the helper. A line break after throw cannot
introduce an automatic semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat width)
open IteratorRegrow.Read (expect)

abbrev Tokens := Lex.Tokens
abbrev lexAll := IteratorResizeEdit.lexAll
abbrev Packet := List Nat

def prefixText := Assignments.ascii "Called getter for "

inductive Argument where
  | array (items : Packet)
  | proxy
  deriving Lean.ToExpr, Repr

inductive Expected where
  | returns | range | type
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Command where
  | resize (n : Nat)
  | call (target : Name) (input : Argument) (offset : Option Nat) (expected : Expected)
  | check (want : Packet)
  deriving Lean.ToExpr, Repr

inductive Piece where
  | helper
  | setup (s : Setup)
  | proxy
  | step (a : Command)
  | close
  deriving Lean.ToExpr, Repr

structure Script where
  setup : Setup
  commands : List Command
  deriving Lean.ToExpr, Repr

namespace Read

def helper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "SetNumOrBigInt",.lp,.word "target",
    .comma,.word "source",.comma,.word "offset",.rp,.lc,.word "if",.lp,
    .word "target",.word "instanceof",.word "BigInt64Array",.word "||",
    .word "target",.word "instanceof",.word "BigUint64Array",.rp,.lc] t
  let t ← take [.word "const",.word "bigIntSource",.eq,.lb,.rb,.semi,.word "for",
    .lp,.word "const",.word "s",.word "of",.word "source",.rp,.lc,
    .word "bigIntSource",.dot,.word "push",.lp,.word "BigInt",.lp,.word "s",
    .rp,.rp,.semi,.rc,.word "source",.eq,.word "bigIntSource",.semi,.rc] t
  let t ← take [.word "if",.lp,.word "offset",.word "==",.word "undefined",.rp,.lc,
    .word "return",.word "target",.dot,.word "set",.lp,.word "source",.rp,.semi,.rc] t
  take [.word "return",.word "target",.dot,.word "set",.lp,.word "source",.comma,
    .word "offset",.rp,.semi,.rc] t

def setup : Reader Setup := fun t => do
  let (s,t) ← TypedRABBatch.Read.setup t
  return (s,← take [.word "const",.word "taFull",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.rp,.semi] t)

def proxy (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "throwingProxy",.eq,.word "new",.word "Proxy",
    .lp,.lc,.rc,.comma,.lc,.word "get",.lp,.word "target",.comma,.word "prop",
    .comma,.word "receiver",.rp,.lc,.word "throw"] t
  let ⟨.word "new",_,false⟩ :: t := t | none
  take [.word "Error",.lp,.str prefixText,.plus,.word "prop",.rp,.semi,.rc,.rc,.rp,.semi] t

end Read
end JsProof.Test262.TypedRABSetTarget
