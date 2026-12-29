import Test262EnumerateIntrinsicIndexRun

/-! Preserve strings and comments via the usual scanner. Greater-than
is accepted only as the operator in the complete > -1 test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.EnumerateIntrinsicIndex
open Values
open EnumerateOwnFlag (localName text endAssert)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)

def step (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c == '>' then some (.symbol (.word ">"),cs) else Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (part,t) ← step line c cs
    let rest ← scan n part.after t
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported intrinsic index token"

def queries (x : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← text (← take [.word "assert",.lp,.word x,.dot,.word "indexOf",.lp] t)
    let t ← endAssert (← take [.rp,.word ">",.minus,.number 1] t)
    return s::(← queries x n t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "Object",.rp,.semi] t
  let p ← queries x 48 t
  guard (!p.isEmpty)
  return p

end JsProof.Test262.EnumerateIntrinsicIndex
