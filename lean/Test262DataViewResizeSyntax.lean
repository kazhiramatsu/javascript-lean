import Test262DataViewResizeSetup

/-! Closed resizable-buffer scripts. Every helper-free script starts
with a typeof assertion and a fresh live buffer. The view has either
an explicitly supplied byte length or an omitted, tracking length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewResize
open Objects DataViews TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

inductive Numeric where
  | number (n : Nat)
  | big (n : Nat)
  | negZero
  deriving Repr, Lean.ToExpr

inductive Expected where
  | undefined
  | value (x : Numeric)
  deriving Repr, Lean.ToExpr

inductive ErrorName where
  | typeError | rangeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  op : Operation
  index : Nat
  value : Option Numeric
  little : Bool
  deriving Repr, Lean.ToExpr

structure Attempt where
  size : Nat
  call : Call
  deriving Repr, Lean.ToExpr

structure Check where
  actual : Attempt
  expected : Expected
  deriving Repr, Lean.ToExpr

structure Program where
  tag : Values.Text
  setup : Setup
  first : Check
  second : Check
  last : Attempt
  resized : ErrorName
  caught : ErrorName
  deriving Repr, Lean.ToExpr

namespace Parser

structure Names where
  buffer : String
  view : String

def distinct : List String → Bool
  | [] => true
  | x :: xs => DataViewRange.Parser.localId x && !xs.contains x && distinct xs

def header : Reader Values.Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word "ArrayBuffer" :: .dot :: .word "prototype" :: .dot :: .word "resize" ::
      .comma :: .text text :: rest => do
    return (text,← AccessorScripts.Parser.endAssertion rest)
  | _ => none

def buffer : Reader (String × Nat × Nat)
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "ArrayBuffer" :: .lp ::
    .decimal size :: .comma :: .lc :: .word "maxByteLength" :: .colon :: .decimal limit ::
    .rc :: .rp :: .semi :: xs => do
    guard (size ≤ 4096 ∧ limit ≤ 4096)
    return ((name,size,limit),xs)
  | _ => none

def region : Reader (Nat × Option Nat)
  | .comma :: .decimal off :: .comma :: .decimal count :: rest => do
    guard (off ≤ 4096 ∧ count ≤ 4096)
    return ((off,some count),rest)
  | .comma :: .decimal off :: rest => if off ≤ 4096 then some ((off,none),rest) else none
  | rest => some ((0,none),rest)

def setup (ts : Tokens) : Option ((Names × Setup) × Tokens) := do
  let ((name,size,limit),.word "var" :: .word view :: .gt :: .word "new" ::
    .word "DataView" :: .lp :: .word base :: xs) ← buffer ts | none
  guard (base = name)
  guard (distinct [name,view])
  let ((off,count),.rp :: .semi :: xs) ← region xs | none
  return ((⟨name,view⟩,⟨size,limit,off,count⟩),xs)

def requested (name : String) : Reader Nat
  | .word "try" :: .lc :: .word target :: .dot :: .word "resize" :: .lp ::
    .decimal n :: .rp :: .semi :: rest => do
    guard (name = target ∧ n ≤ 4096)
    return (n,rest)
  | _ => none

def handler (reserved : List String) : Tokens → Option Tokens
  | .rc :: .word "catch" :: .lp :: .word caught :: .rp :: .lc :: rest => do
    guard (DataViewRange.Parser.localId caught && !reserved.contains caught)
    return rest
  | _ => none

def numeric : Reader Numeric
  | .decimal n :: xs => if n ≤ 4096 then some (.number n,xs) else none
  | .bigint (.ofNat n) :: xs => if n ≤ 4096 then some (.big n,xs) else none
  | .sign true :: .decimal 0 :: xs => some (.negZero,xs)
  | _ => none

def expected : Reader Expected
  | .word "undefined" :: xs => some (.undefined,xs)
  | xs => do
    let (x,xs) ← numeric xs
    return (.value x,xs)

end Parser
end JsProof.Test262.DataViewResize
