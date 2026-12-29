import Test262BufferSliceLex

/-!
A single binding shape is enforced for each sequence. The ordinary and shared
empty-buffer sources use different top-level declarations. The returned expression
must start without an intervening line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlice
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take ascii finish family throws value)


namespace Read

def number : Tokens → Option (Number × Tokens)
  | ⟨.word "NaN",_⟩ :: ts => some (.nan,ts)
  | ⟨.word "Infinity",_⟩ :: ts => some (.posInfinity,ts)
  | ⟨.tenths 4 5,_⟩ :: ts => some (halfNine,ts)
  | ⟨.number n,_⟩ :: ts => some (.ofNat n,ts)
  | _ => none

def optional : Tokens → Option (Option Number × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (none,ts)
  | ⟨.minus,_⟩ :: ts => do
    let (x,r) ← number ts
    return (some x.negate,r)
  | ⟨.plus,_⟩ :: ts => do
    let (x,r) ← number ts
    return (some x,r)
  | ts => do
    let (x,r) ← number ts
    return (some x,r)

def arguments : Tokens → Option (Arguments × Tokens)
  | ⟨.rp,_⟩ :: ts => some (.absent,ts)
  | ts => do
    let (x,r) ← optional ts
    if let some t := take [.rp] r then return (.start x,t)
    let (y,r) ← optional (← take [.comma] r)
    return (.pair x y,← take [.rp] r)

def endCheck : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.comma,_⟩ :: ts => take [.rp,.semi] ts
  | ts => finish ts

def lengthCheck (args : Arguments) (ts : Tokens) : Option (Trial × Tokens) := do
  let r ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
    .word "byteLength",.comma] ts
  let (v,r) ← value r
  return (⟨args,.length v⟩,← endCheck r)

def result (name : String) := ([.word "result",.eq,.word name,.dot,.word "slice",.lp] : List Lexeme)

def direct (name : String) (ts : Tokens) : Option (Trial × Tokens) := do
  let (args,r) ← arguments (← take (result name) ts)
  lengthCheck args r

def declared (ts : Tokens) : Option (Trial × Tokens) := do
  let call := [.word "var"] ++ result "arrayBuffer"
  if let some r := take call ts then
    lengthCheck .absent (← take [.rp] r)
  else
    let (x,r) ← optional (← take [.word "var",.word "start",.eq] ts)
    if let some t := take [.semi] r then
      let t ← take (call ++ [.word "start",.rp]) t
      lengthCheck (.start x) t
    else
      let (y,r) ← optional (← take [.comma,.word "end",.eq] r)
      let r ← take ([.semi] ++ call ++ [.word "start",.comma,.word "end",.rp]) r
      lengthCheck (.pair x y) r

def repeated (f : Tokens → Option (Trial × Tokens)) : Nat → Tokens → Option (List Trial)
  | 0, _ => none
  | fuel+1, ts => do
    let (trial,r) ← f ts
    if r.isEmpty then return [trial]
    return trial :: (← repeated f fuel r)

def zero (ts : Tokens) : Option Program := do
  let ⟨.word name,_⟩ :: r ← take [.word "const"] ts | none
  let ⟨.word c,_⟩ :: r ← take [.eq,.word "new"] r | none
  let s ← family c
  guard (name = (if s then "sharedArrayBuffer" else "arrayBuffer"))
  let r ← take [.lp,.number 0,.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word name,
    .dot,.word "slice",.lp,.rp,.comma,.word name] r
  let r ← endCheck r
  let (first,r) ← direct name (← take [.word (if s then "var" else "let")] r)
  let f := fun t => if s then (take [.word "var"] t).bind (direct name) else direct name t
  let rest ← repeated f 8 r
  return .slices s 0 (⟨.absent,.distinct⟩ :: first :: rest)

def argument (name : String) (ts : Tokens) : Option (Hook × Tokens) := do
  let ⟨.str msg,_⟩ :: r ← take [.word "var",.word name,.eq,.lc,.word "valueOf",.colon,
    .word "function",.lp,.rp,.lc,.word "log",.addEq] ts | none
  let r ← take [.semi,.word "return"] r
  let tok :: _ := r | none
  guard (!tok.line)
  let (x,r) ← number r
  return (⟨msg,x⟩,← take [.semi,.rc,.rc,.semi] r)

def effects (s : Bool) (n : Nat) (ts : Tokens) : Option Program := do
  let (a,r) ← argument "start" (← take [.word "var",.word "log",.eq,.str [],.semi] ts)
  let (b,r) ← argument "end" r
  let ⟨.str log,_⟩ :: r ← take [.word "arrayBuffer",.dot,.word "slice",.lp,.word "start",.comma,
    .word "end",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "log",.comma] r | none
  let [] ← endCheck r | none
  return .slices s n [⟨.hooks ⟨a,b⟩,.effects log⟩]

def lengths (ts : Tokens) : Option Program := do
  let (s,n,r) ← BufferSpecies.Read.creation ts
  if let some more := take [.word "var",.word "result",.semi] r then
    return .slices s n (← repeated (direct "arrayBuffer") 8 more)
  if let some calls := repeated declared 8 r then return .slices s n calls
  effects s n r

end Read

end JsProof.Test262.BufferSlice
