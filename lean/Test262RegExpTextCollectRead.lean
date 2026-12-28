import Test262RegExpTextCollectRun

/-! The first region calls the declared function with a global regexp.
The optional second region has a separate const string. Its direct calls
must use that very binding. No inferred argument names, missing rows,
array holes or Unicode flag combinations are accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTextCollect
open RegExpBorrowedText (Literal Header)
open RegExpTextScan (Tokens Reader)

namespace Parser
open RegExpBorrowedText.Parser (start clean args assertion close rows)
open Values (Text Datum)

def decl : Reader String
  | .basic (.word "const") :: .basic (.word name) :: .basic .gt :: xs => some (name,xs)
  | _ => none

def fromArray : Tokens → Option Tokens
  | .basic (.word "Array") :: .basic .dot :: .basic (.word "from") :: .basic .lp :: xs =>
    some xs
  | _ => none

def selector : Reader Selector
  | .basic (.word param) :: .basic (.word "=>") :: .basic (.word base) :: xs => do
    guard (base = param ∧ clean [param])
    match xs with
    | .basic .lb :: .basic (.decimal 0) :: .basic .rb :: rest => some (⟨param,false⟩,rest)
    | .basic .dot :: .basic (.word "index") :: rest => some (⟨param,true⟩,rest)
    | _ => none
  | _ => none

def projection (source : String) : Reader (String × Selector) := fun ts => do
  let (name,.basic (.word k) :: .basic .dot :: .basic (.word "map") :: .basic .lp :: xs) ←
    decl ts | none
  guard (source = k)
  let (p,.basic .rp :: .basic .semi :: tail) ← selector xs | none
  return ((name,p),tail)

def concatenation (left right : String) : Tokens → Option Tokens
  | .basic (.word "return") :: .basic (.word l) :: .basic .dot :: .basic (.word "concat") ::
      .basic .lp :: .basic (.word r) :: .basic .rp :: .basic .semi :: .basic .rc :: xs => do
    guard (l = left ∧ r = right)
    return xs
  | _ => none

def method : Reader (Header × Steps) := fun ts => do
  let (f,xs) ← start ts
  guard (f.extra.isNone)
  let (source,tail) ← decl xs
  let .basic .rp :: .basic .semi :: rest ← RegExpBorrowedText.Parser.call "matchAll" f (← fromArray tail) | none
  let ((left,l),ys) ← projection source rest
  let ((right,r),zs) ← projection source ys
  guard (clean (source :: left :: right :: f.names))
  let endBody ← concatenation left right zs
  return ((f,⟨source,left,l,right,r⟩),endBody)

def checkGlobal (r : Literal) : Bool :=
  match RegExpTextClone.compile r with
  | some c => c.code.global
  | none => false

def localCall (f : Header) : Reader (Option Extra × Literal) := fun ts => do
  let (r,.basic .rp :: rest) ← args f ts | none
  guard (checkGlobal r)
  return ((none,r),rest)

def directCall (name : String) (s : Text) : Reader (Option Extra × Literal) := fun ts => do
  let .basic (.word k) :: .basic .dot :: .basic (.word "matchAll") :: .basic .lp ::
    .literal raw flags :: .basic .rp :: .basic .comma :: xs ← fromArray ts | none
  let r : Literal := ⟨raw,flags⟩
  guard (name = k ∧ checkGlobal r)
  let (p,.basic .rp :: tail) ← selector xs | none
  return ((some ⟨name,s,p⟩,r),tail)

def comparison : Reader Expected
  | .basic .comma :: xs => do
    let (ds,.basic .rp :: .basic .comma :: .basic (.word "undefined") :: tail) ←
      RegExpTextMatch.array xs | none
    return (.array ds,← close tail)
  | _ => none

def size : Reader Expected
  | .basic .dot :: .basic (.word "length") :: .basic .comma :: .basic (.decimal n) :: xs =>
    do return (.length n,← close xs)
  | _ => none

def row (read : Reader (Option Extra × Literal)) : Reader Row := fun ts => do
  let xs ← assertion "sameValue" ts
  let (input,expected) := match assertion "compareArray" xs with
    | none => (xs,size)
    | some start => (start,comparison)
  let ((extra,r),tail) ← read input
  let (e,rest) ← expected tail
  return (⟨extra,r,e⟩,rest)

def remaining (f : Header) (s : Steps) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    if let some (name,.basic (.text subject) :: .basic .semi :: rest) := decl ts then
      guard (clean (name :: s.input :: s.first :: s.second :: f.names) && !rest.isEmpty)
      rows (row (directCall name subject)) fuel rest
    else
      let (r,xs) ← row (localCall f) ts
      return r :: (← remaining f s fuel xs)

end Parser

abbrev lexAll := RegExpTextScan.lexAll
def parse (ts : Tokens) : Option Program := do
  let ((header,steps),xs) ← Parser.method ts
  let (first,rest) ← Parser.row (Parser.localCall header) xs
  return ⟨header,steps,first :: (← Parser.remaining header steps rest.length rest)⟩

end JsProof.Test262.RegExpTextCollect
