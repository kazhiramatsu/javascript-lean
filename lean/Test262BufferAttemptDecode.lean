import Test262BufferAttemptModel
import Test262BufferSlotsDecode

/-!
The grammar ties every method spelling to its actual constructor, receiver,
arguments and expected error. The two coercion effects occur at distinct positions.
Return of an object and the arrow in the captured-buffer test forbid line terminators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferAttempt
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take options finish ascii)


namespace Read
open BufferSlots.Read (throws)

def method (op : Operation) : List Lexeme :=
  [.word (ctor op),.dot,.word "prototype",.dot,.word op.name]

def declaration (s : Bool) (id : String) (n : Nat) (m : Option Nat) : List Lexeme :=
  [.word id,.eq,.word "new",.word (if s then "SharedArrayBuffer" else "ArrayBuffer"),.lp,.number n] ++
  (match m with
    | none => []
    | some max => [.comma,.lc,.word "maxByteLength",.colon,.number max,.rc]) ++ [.rp,.semi]

def isFunction (op : Operation) (ts : Tokens) :=
  take ([.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] ++ method op ++
    [.comma,.str (ascii "function"),.rp,.semi]) ts

def isExtensible (op : Operation) (ts : Tokens) : Option Scenario := do
  let [] ← take ([.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp] ++
    method op ++ [.rp,.rp,.semi]) ts | none
  return .extensible

def badCall (op : Operation) (r : List Lexeme) :=
  throws (method op ++ [.dot,.word "call",.lp] ++ r ++ [.rp])

def objects (op : Operation) (ts : Tokens) : Option Scenario := do
  let r ← throws (method op ++ [.lp,.rp]) ts
  let r ← badCall op [.lc,.rc] r
  let [] ← badCall op [.lb,.rb] r | none
  return .objects

def primitives (op : Operation) (ts : Tokens) : Option Scenario := do
  let r ← badCall op [.word "undefined"] ts
  let r ← badCall op [.word "null"] r
  let r ← badCall op [.word "true"] r
  let r ← badCall op [.str []] r
  let r ← take [.word "var",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi] r
  let r ← badCall op [.word "symbol"] r
  let r ← badCall op [.number 1] r
  let [] ← badCall op [.word "1n"] r | none
  return .primitives

def detach (x : String) : List Lexeme := [.word "$DETACHBUFFER",.lp,.word x,.rp,.semi]

def use (op : Operation) (xs : List Lexeme) :=
  [.word "ab",.dot,.word op.name,.lp] ++ xs ++ [.rp]

def detached (op : Operation) (ts : Tokens) : Option Scenario := do
  guard (!op.shared)
  let r ← take ([.word "var"] ++ declaration false "ab" 1 none ++ detach "ab") ts
  let [] ← throws (use op []) r | none
  return .detached

def afterType (op : Operation) (ts : Tokens) : Option Scenario := do
  let r ← isFunction op ts
  objects op r <|> primitives op r <|> detached op r

def other (op : Operation) (ts : Tokens) : Option Scenario := do
  let v := if op.shared then "ab" else "sab"
  let r ← take ([.word "var"] ++ declaration (!op.shared) v 0 none) ts
  let [] ← badCall op [.word v] r | none
  return .other

def wrongSize (op : Operation) (ts : Tokens) (n : Nat) : Option Tokens := do
  let r ← take (declaration op.shared "ab" 4 none) ts
  throws (use op [.number n]) r

def fixed (op : Operation) (ts : Tokens) : Option Scenario := do
  guard op.needsLimit
  let r ← isFunction op (← take [.word "var",.word "ab",.semi] ts)
  let [] ← fixedSizes.foldlM (wrongSize op) r | none
  return .fixed

def range (op : Operation) (ts : Tokens) : Option Scenario := do
  let init := if op.needsLimit then declaration op.shared "ab" 4 (some 4)
              else declaration false "ab" 0 none
  let r ← take ([.word "var"] ++ init ++
    [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
     .word "function",.lp,.rp,.lc]) ts
  let excessive := if op.needsLimit then 5 else 2^53
  if let some t := take (use op [.number excessive] ++ [.semi,.rc]) r then
    let [] ← finish t | none
    return .excessive
  guard op.needsLimit
  let [] ← finish (← take (use op [.minus,.number 1] ++ [.semi,.rc]) r) | none
  return .negative

def emit (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.lc,false⟩ :: r ← take [.word name,.colon,.word "function",.lp,.rp,.lc,
    .word "log",.dot,.word "push",.lp,.str (ascii name),.rp,.semi,.word "return"] ts | none
  take [.rc,.semi,.rc] r

def logEntry (i : Nat) (s : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "log",.lb,.number i,.rb,.comma,
    .str (ascii s),.rp,.semi]

def hostile (op : Operation) (ts : Tokens) : Option Scenario := do
  let r ← take [.word "var",.word "log",.eq,.lb,.rb,.semi,.word "var",.word "newLength",.eq,.lc] ts
  let r ← emit "toString" r
  let r ← emit "valueOf" (← take [.comma] r)
  let r ← take ([.rc,.semi,.word "var"] ++
    declaration op.shared "ab" 0 (if op.needsLimit then some 4 else none)) r
  let r ← throws (use op [.word "newLength"]) r
  let [] ← take ([.word "assert",.dot,.word "sameValue",.lp,.word "log",.dot,.word "length",
    .comma,.number 2,.rp,.semi] ++ logEntry 0 "valueOf" ++ logEntry 1 "toString") r | none
  return .hostile

def hook (inside : Bool) (ts : Tokens) : Option Tokens := do
  let r ← take ([.lc,.word "const"] ++ declaration false "rab" 64 (some 1024) ++
    (if inside then [] else detach "rab") ++
    [.word "let",.word "called",.eq,.word "false",.semi,.word "assert",.dot,.word "throws",
     .lp,.word "TypeError",.comma,.lp,.rp]) ts
  let ⟨.arrow,false⟩ :: r := r | none
  take ([.word "rab",.dot,.word "resize",.lp,.lc,.word "valueOf",.lp,.rp,.lc] ++
    (if inside then detach "rab" else []) ++
    [.word "called",.eq,.word "true",.semi,.rc,.rc,.rp,.rp,.semi,
     .word "assert",.lp,.word "called",.rp,.semi,.rc]) r

def reenter (ts : Tokens) : Option Program := do
  let [] ← hook false (← hook true ts) | none
  return ⟨.resize,.reenter⟩

def readOp (op : Operation) (ts : Tokens) : Option Program := do
  let test ← isExtensible op ts <|> afterType op ts <|> other op ts <|> fixed op ts <|>
    range op ts <|> hostile op ts
  return ⟨op,test⟩
end Read

def parse (ts : Tokens) : Option Program :=
  Read.reenter ts <|> Read.readOp .resize ts <|> Read.readOp .grow ts <|>
    Read.readOp (.move .transfer) ts <|> Read.readOp (.move .fixed) ts

end JsProof.Test262.BufferAttempt
