import Test262RegExpConsistencyRun

/-! A single captured alphanumeric character in a fresh flagless
literal. RegExpSyntax.literal and RegExpAttempt still parse and execute
its original spelling. Only the static descriptor surface is variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpConsistency
open Values
open Assignments (ascii)
open EnumerateOwnFlag (text endAssert)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word)
open FunctionConsistency (defineCall snapshot condition slot)

def step (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/', '('::x::')'::'/'::tail =>
    if ('a' ≤ x && x ≤ 'z') || ('A' ≤ x && x ≤ 'Z') || digit x then
      some (.symbol (.word (String.ofList ['/','(',x,')','/'])),tail)
    else none
  | _,_ => Runtime.Lex.read false line c cs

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
  | none => reject "syntax" "unsupported RegExp static descriptor token"

def beginCall (ts : Tokens) : Option (Text × Tokens) := do
  let (k,_) ← text (← take [.word "Reflect",.dot,.word "defineProperty",.lp,.word "RegExp",.comma] ts)
  guard (k = ascii "$1" ∨ k.head? = some 95)
  return (k,← defineCall "RegExp" k ts)

def asserted (d : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word d,.dot]

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "if",.lp] ts then
    let (k,t) ← beginCall t
    let (d,t) ← snapshot "RegExp" k (← take [.rp,.lc] t)
    let (f,t) ← slot (← asserted d t)
    let (b,t) ← word (← take [.comma] t)
    guard (b == "true" || b == "false")
    let [] ← take [.rc] (← endAssert t) | none
    return ⟨k,.status f (b == "true")⟩
  let (k,t) ← beginCall ts
  let (d,t) ← snapshot "RegExp" k (← take [.semi] t)
  let (rx,t) ← word (← condition d t)
  guard ((bytes rx).head? = some '/')
  let (s,t) ← text (← take [.dot,.word "exec",.lp] t)
  guard (s.length ≤ 32)
  let (next,t) ← snapshot "RegExp" k (← take [.rp,.semi] t)
  guard (d != next)
  let (a,t) ← slot (← asserted d t)
  let (b,t) ← slot (← take [.comma,.word next,.dot] t)
  let [] ← take [.rc] (← endAssert t) | none
  return ⟨k,.across ⟨rx,s⟩ a b⟩

end JsProof.Test262.RegExpConsistency
