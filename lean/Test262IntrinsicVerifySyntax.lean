import Test262IntrinsicType
import Test262PropertyResults
import Test262ConstantProbe

/-!
A typeof query followed by a complete verifyProperty probe of the same
reference or its function metadata. Retain symbol keys as symbol references.
The helper may mutate the receiver. No statement follows it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := IntrinsicType.lexAll

inductive Target where
  | path (x : IntrinsicType.Path)
  | symbolic (root symbol : String)
  deriving Repr, Lean.ToExpr

def Target.tokens : Target → List Runtime.Lexeme
  | .path (.global x) => [.word x]
  | .path (.field x k) => [.word x,.dot,.word k]
  | .path (.member x k) => [.word x,.dot,.word "prototype",.dot,.word k]
  | .symbolic x k =>
    [.word x,.dot,.word "prototype",.lb,.word "Symbol",.dot,.word k,.rb]

def Target.holder : Target → List Runtime.Lexeme
  | .path (.global _) => [.word "this"]
  | .path (.field x _) => [.word x]
  | .path (.member x _) | .symbolic x _ => [.word x,.dot,.word "prototype"]

def Target.label : Target → List Runtime.Lexeme
  | .path (.global k) | .path (.field _ k) | .path (.member _ k) =>
    [.str (GeneratorMeta.ascii k)]
  | .symbolic _ k => [.word "Symbol",.dot,.word k]

inductive Selection where
  | direct
  | name
  | length
  deriving Repr, Lean.ToExpr

inductive Extra where
  | none
  | repeatType (expected : V)
  | readName (expected : V)
  | attempts
  deriving Repr, Lean.ToExpr

inductive Expected where
  | absent
  | self
  | literal (v : V)
  deriving Repr, Lean.ToExpr

structure Fields where
  value : Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  target : Target
  expected : V
  extra : Extra
  primordial : Bool
  selection : Selection
  fields : Fields
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IntrinsicVerify
