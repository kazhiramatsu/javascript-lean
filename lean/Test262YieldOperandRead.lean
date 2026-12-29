import Test262YieldOperandObserve
import Test262KeyedScan

/-!
Admit a complete series of next calls, binding the observed
constructor or iterator identity exactly. A split yield followed by an
identifier would be two statements and is conservatively rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldOperand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)


abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (take word datum label Reader)

def start := take [.word "function",.word "*",.word "g",.lp,.rp,.lc]

def operand (name : String) (t : Tokens) : Option Tokens := do
  let ⟨.word x,_,false⟩::rest ← take [.word "yield"] t | none
  guard (x = name)
  take [.semi] rest

def scopeBody : Reader Body := fun t => do
  let (x,t) ← datum (← take [.word "var",.word "x",.eq] (← start t))
  let t ← operand "x" (← take [.semi] t)
  let (y,t) ← datum (← take [.word "with",.lp,.lc,.word "x",.colon] t)
  let t ← operand "x" (← take [.rc,.rp,.lc] t)
  let t ← operand "x" (← take [.rc] t)
  return (.withScope x y,← take [.rc] t)

def accessor : Reader Body := fun t => do
  let t ← take [.word "var",.word "callCount",.eq,.decimal 0,.semi,.word "var",
    .word "iterSpy",.eq,.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,
    .comma,.word "Symbol",.dot,.word "iterator",.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word "callCount",.word "+=",.decimal 1,.semi,
    .rc,.rc,.rp,.semi] t
  let t ← operand "iterSpy" (← start t)
  return (.getter,← take [.rc] t)

def missing : Reader Body := fun t => do
  let t ← start (← take [.word "var",.word "err",.semi] t)
  let t ← operand "test262unresolvable" (← take [.word "try",.lc] t)
  return (.absent,← take [.rc,.word "catch",.lp,.word "_err",.rp,.lc,.word "err",.eq,
    .word "_err",.semi,.rc,.rc] t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def result (k : String) (t : Tokens) : Option Tokens := do
  take [.word "result",.dot,.word k,.comma] (← same t)

def expected (allowSpy : Bool) : Reader V := fun t => do
  if allowSpy then
    if let some u := take [.word "iterSpy"] t then
      return (.object spy,← take [.semi] (← label u))
  let (d,t) ← datum t
  return (.primitive d,← take [.semi] (← label t))

def additional (b : Body) : Reader More := fun t => do
  match b with
  | .withScope .. => return (.noCheck,t)
  | .getter =>
    let (n,t) ← expected false (← take [.word "callCount",.comma] (← same t))
    return (.count n,t)
  | .absent =>
    let (kind,t) ← expected false (← take [.word "typeof",.word "err",.comma] (← same t))
    let t ← take [.word "err",.dot,.word "constructor",.comma,.word "ReferenceError"] (← same t)
    return (.error kind (.object referenceCtor),← take [.semi] (← label t))

def row (b : Body) : Reader Seen := fun t => do
  let t ← take [.word "result",.eq,.word "iter",.dot,.word "next",.lp,.rp,.semi] t
  let isSpy := match b with | .getter => true | _ => false
  let (value,t) ← expected isSpy (← result "value" t)
  let (done,t) ← expected false (← result "done" t)
  let (more,t) ← additional b t
  return (⟨value,done,more⟩,t)

def rows (b : Body) : Nat → Tokens → Option (List Seen)
  | 0,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (head,rest) ← row b t
    return head::(← rows b n rest)
end Read

def parse (t : Tokens) : Option Program := do
  let (b,t) ← Read.scopeBody t <|> Read.accessor t <|> Read.missing t
  let t ← KeyedTable.Read.take [.word "var",.word "iter",.eq,.word "g",.lp,.rp,.semi,
    .word "var",.word "result",.semi] t
  let count := match b with | .withScope .. => 4 | .getter => 2 | .absent => 1
  return ⟨b,← Read.rows b count t⟩
end JsProof.Test262.YieldOperand
