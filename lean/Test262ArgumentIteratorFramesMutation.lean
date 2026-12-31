import Test262ArgumentIteratorFramesMethods

/-! Parameter writes, numeric writes, deletion and descriptor redefinition all use the ordinary argument-map executable. A symbol is never an indexed link. The explicit one-step or multi-step derivation is retained. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

inductive Change where
  | assignSymbol (n : Nat)
  | defineSymbol (n : Nat) (w e c : Bool)
  | erase
  | second (n : Nat)
  | size (n : Nat)
  | index (k n : Nat)
  | replace
  deriving Lean.ToExpr

def boolExpr (b : Bool) := Expr.scalar (.constant (.flag b))
def args := Expr.name "arguments"

def attrs (n : Nat) (w e c : Bool) :=
  let a := Expr.field .literal (ascii "value") (nat n)
  let a := Expr.field a (ascii "writable") (boolExpr w)
  let a := Expr.field a (ascii "enumerable") (boolExpr e)
  Expr.field a (ascii "configurable") (boolExpr c)

def Change.statement : Change → Statement
  | .assignSymbol n => .act (.write args .iteratorSymbol (nat n))
  | .defineSymbol n w e c =>
    .act (.evaluate (.apply (.define false) args .iteratorSymbol (attrs n w e c)))
  | .erase => .act (.delete args .iteratorSymbol)
  | .second n => .assign "b" (nat n)
  | .size n => .act (.write args (DescriptorScripts.string (ascii "length")) (nat n))
  | .index k n => .act (.write args (nat k) (nat n))
  | .replace => .act (.write args .iteratorSymbol (.closure .opaqueFunction))

def change (m : Frame) (c : Change) :=
  ArgumentScripts.advance false false m c.statement

theorem changed {m c t} (ok : change m c = some t) :
    ArgumentScripts.Transition false false m c.statement t ∧ t.id = m.id := by
  have h := ArgumentScripts.advance_iff.mp ok
  obtain ⟨a,b,o,u,r,s,j,i⟩ := h
  exact ⟨⟨a,b,o,u,r,s,j,i⟩,i⟩

end JsProof.Test262.ArgumentIteratorFrames
