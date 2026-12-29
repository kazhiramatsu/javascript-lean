import ObjectBufferMoveViews
import Test262BufferSlotsDecode

/-!
Dense Uint8Array source writes and destination reads are checked at every explicit
index. Omission of a length is distinct from a length of zero. The detached-buffer
slice assertion and each optional pair of destination slot assertions are required in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMove
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Move

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take options finish same throws)


abbrev lex := BufferSlots.lex

structure Program where
  size : Nat
  limit : Option Nat
  contents : List Nat
  method : Method
  length : Option Nat
  sourceLength : Datum
  resizable : Option Datum
  destLength : Datum
  maximum : Option Datum
  expected : List Datum
  deriving Lean.ToExpr, DecidableEq, Repr

namespace Read

def view (a b : String) (ts : Tokens) : Option Tokens :=
  take [.word "var",.word a,.eq,.word "new",.word "Uint8Array",.lp,.word b,.rp,.semi] ts

def writes (i : Nat) : Nat → Tokens → Option (List Nat × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let ⟨.number v,_⟩ :: r ← take [.word "sourceArray",.lb,.number i,.rb,.eq] ts | none
    guard (v ≤ 255)
    let (vs,t) ← writes (i+1) n (← take [.semi] r)
    return (v :: vs,t)

def move (ts : Tokens) : Option (Method × Option Nat × Tokens) := do
  let ⟨.word fn,_⟩ :: r ← take [.word "var",.word "dest",.eq,.word "source",.dot] ts | none
  let method ← match fn with
    | "transfer" => some Method.transfer
    | "transferToFixedLength" => some .fixed
    | _ => none
  let t ← take [.lp] r
  if let some rest := take [.rp,.semi] t then return (method,none,rest)
  let ⟨.number n,_⟩ :: t := t | none
  guard (n ≤ 32)
  return (method,some n,← take [.rp,.semi] t)

def property (v : String) (k : Accessor) (ts : Tokens) : Option (Datum × Tokens) := do
  let (actual,d,r) ← same v false ts
  guard (actual = k)
  return (d,r)

def expect (i : Nat) : Nat → Tokens → Option (List Datum)
  | 0,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let ⟨.number v,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "destArray",.lb,.number i,.rb,.comma] ts | none
    guard (v ≤ 255)
    return .number (.ofNat v) :: (← expect (i+1) n (← finish r))

def bytesOut (length : Nat) (ts : Tokens) : Option (List Datum) := do
  if length = 0 then
    guard ts.isEmpty
    return []
  expect 0 length (← view "destArray" "dest" ts)

def destination (n : Nat) (ts : Tokens) :
    Option (Option Datum × Datum × Option Datum × List Datum) := do
  if let some (r,t) := property "dest" .resizable ts then
    let (d,t) ← property "dest" (.byteLength false) t
    let (m,t) ← property "dest" (.maxByteLength false) t
    return (some r,d,some m,← bytesOut n t)
  let (d,t) ← property "dest" (.byteLength false) ts
  return (none,d,none,← bytesOut n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let ⟨.number n,_⟩ :: r ← take [.word "var",.word "source",.eq,.word "new",
    .word "ArrayBuffer",.lp] ts | none
  guard (n ≤ 32)
  let (limit,r) ← options r
  let (contents,r) ← Read.writes 0 n (← Read.view "sourceArray" "source" r)
  let (op,length,r) ← Read.move r
  let (src,r) ← Read.property "source" (.byteLength false) r
  let r ← throws [.word "source",.dot,.word "slice",.lp,.rp] r
  let (res,dest,m,observations) ← Read.destination (length.getD n) r
  return ⟨n,limit,contents,op,length,src,res,dest,m,observations⟩

end JsProof.Test262.BufferMove
