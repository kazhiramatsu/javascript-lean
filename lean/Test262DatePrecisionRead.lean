import Test262DatePrecisionRun

/-!
The decimal scanner admits at most twenty integer digits. Larger
than safe integers are tagged with zero fractional places so the
same digit coefficient is rounded exactly once by Decimal.ofParts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DatePrecision
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take word)
open EnumerateOwnFlag (localName endAssert)
open ObjectBox.Scanner (digits magnitude)

def integer (c : Char) (cs : List Char) : Option (Lexeme × List Char) := do
  let (whole,t) := digits cs
  guard (whole.length < 20 && (c != '0' || whole.isEmpty) && !t.head?.any idPart)
  let n := magnitude (c.toNat - 48) whole
  return ((if n ≤ 9007199254740991 then .number n else .tenths n 0),t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    if digit c then
      let (v,t) ← integer c cs
      return ⟨v,line⟩::(← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "datePrecision" "unsupported integer token"

def observation (x : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (op,t) ← word (← take [.word "assert",.dot] ts)
  guard (op == "sameValue" || op == "notSameValue")
  let (method,t) ← word (← take [.lp,.word x,.dot] t)
  guard (method == "valueOf" || method == "getTime")
  let (want,t) ← DateUtc.numeric (← take [.lp,.rp,.comma] t)
  return (⟨method == "valueOf",want,op == "sameValue"⟩,← endAssert t)

def observations (x : String) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (p,t) ← observation x t
    return p::(← observations x k t)

def parse (ts : Tokens) : Option Program := do
  let (v,t) ← word ts
  if v == "var" || v == "const" then
    let (x,t) ← localName t
    guard (x != "Date" && x != "NaN" && x != "Infinity" && x != "undefined")
    let (args,t) ← DateUtc.args 7 (← take [.eq,.word "new",.word "Date",.lp] t)
    let ps ← observations x 8 (← take [.semi] t)
    guard (!args.isEmpty && !ps.isEmpty)
    return .receiver args ps
  else return .utc (← DateUtc.parse ts)

end JsProof.Test262.DatePrecision
