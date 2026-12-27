import Test262DataViewHelpersDefine
import Test262DataViewHelpersDetach

/-! Script forms whose pinned helpers require mutually exclusive
capabilities. Header-based helper selection is checked by the case
adapter. Neither lexing nor execution uses the source path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewHelpers
open TypedArrayBrands

abbrev lexAll := DataViewScan.lexAll

inductive Helper where
  | isConstructor | detach | property
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | test (expected : Bool) (setup : Setup)
  | count (c : Counter)
  | probe (p : Shape)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Helper
  | .test .. => .isConstructor
  | .count _ => .detach
  | .probe _ => .property

namespace Parser

def distinct : List String → Bool
  | [] => true
  | x :: xs => DataViewRange.Parser.localId x && !xs.contains x && distinct xs

def boolean : Lex.Kind → Option Bool
  | .word "true" => some true
  | .word "false" => some false
  | _ => none

def buffer : Reader (Bool × Nat)
  | .word "new" :: .word ctor :: .lp :: xs => do
    guard (ctor = "ArrayBuffer" ∨ ctor = "SharedArrayBuffer")
    let (n,rest) ← TypedArrayBrands.Parser.size xs
    return ((ctor == "SharedArrayBuffer",n),rest)
  | _ => none

def offset : Reader (Option Nat)
  | .rp :: .semi :: xs => some (none,xs)
  | .comma :: .decimal n :: .rp :: .semi :: xs =>
    if n ≤ 4096 then some (some n,xs) else none
  | _ => none

def constructor : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" ::
    .lp :: .word "DataView" :: .rp :: .comma :: flag :: rest => do
    let expected ← boolean flag
    let .word "new" :: .word "DataView" :: .lp :: xs ← AccessorScripts.Parser.endAssertion rest
      | none
    let ((shared,n),xs) ← buffer xs
    let (off,[]) ← offset xs | none
    return .test expected ⟨shared,n,off⟩
  | _ => none

structure CounterHead where
  name : String
  index : String
  first : Nat
  add : Nat
  returned : Nat

def hook : Reader CounterHead
  | .word "var" :: .word name :: .gt :: .decimal first :: .semi ::
    .word "var" :: .word obj :: .gt :: .lc :: .word "valueOf" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: .word dest :: .word "+=" :: .decimal amount ::
    .semi :: .word "return" :: .decimal n :: .semi :: .rc :: .rc :: .semi :: xs => do
    guard (name = dest ∧ first ≤ 4096 ∧ amount ≤ 4096 ∧ n ≤ 4096)
    return (⟨name,obj,first,amount,n⟩,xs)
  | _ => none

def disconnect : Reader (String × Nat)
  | .word "var" :: .word name :: .gt :: xs => do
    let ((false,n),.semi :: .word "$DETACHBUFFER" :: .lp :: .word source :: .rp ::
      .semi :: xs) ← buffer xs | none
    guard (source = name)
    return ((name,n),xs)
  | _ => none

def invoke (b arg : String) : Reader DataViewDirect.Thrown
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (error,.comma :: .word "function" :: .lp :: .rp :: .lc ::
      .word "new" :: .word "DataView" :: .lp :: .word buf :: .comma :: .word obj ::
      .rp :: .semi :: .rc :: xs) ← DataViewDirect.Parser.error xs | none
    guard (buf = b ∧ obj = arg)
    return (error,← AccessorScripts.Parser.endAssertion xs)
  | _ => none

def counter (ts : Tokens) : Option Program := do
  let (c,xs) ← hook ts
  let ((b,n),xs) ← disconnect xs
  guard (distinct [b,c.name,c.index])
  let (error,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word tested ::
      .comma :: .decimal expected :: xs) ← invoke b c.index xs | none
  guard (tested = c.name ∧ expected ≤ 8192)
  let [] ← AccessorScripts.Parser.endAssertion xs | none
  return .count ⟨c.first,c.add,c.returned,n,error,expected⟩

end Parser
end JsProof.Test262.DataViewHelpers
