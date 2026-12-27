import Test262AsyncPromiseMixedReadLink

/-!
All entries must be real native promises. The single constructor form calls its own reject function exactly once. A nested Promise.all has one rejected input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (take variableId)
open JsProof.Test262.Runtime (Lexeme)

def seed : Reader Seed := fun ts => do
  if let some tail := take [.word "new",.word "Promise",.lp,.lp] ts then
    let ⟨.word ignored,_⟩ :: tail := tail | none
    guard (ignored == "_" || ignored == "resolve")
    let tail ← arrow [.word "reject",.lp] (← take [.comma,.word "reject",.rp] tail)
    let (x,tail) ← literal tail
    return (.executor x,← take [.rp,.rp] tail)
  let ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: tail ← take [.word "Promise",.dot] ts | none
  if method == "all" then
    let (x,tail) ← literal (← take [.lb,.word "Promise",.dot,.word "reject",.lp] tail)
    return (.nested x,← take [.rp,.rb,.rp] tail)
  guard (method == "resolve" || method == "reject")
  let (x,tail) ← literal tail
  return (.immediate (method == "reject") x,← take [.rp] tail)

def input : Reader Input := fun ts => do
  if let some (x,tail) := seed ts then
    let (r,tail) ← link tail
    return (⟨x,r,false⟩,tail)
  let (x,tail) ← seed (← take [.word "Promise",.dot,.word "resolve",.lp] ts)
  let (r,tail) ← link tail
  return (⟨x,r,true⟩,← take [.rp] tail)

def values : Nat → Reader (List Input)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: tail => some ([],tail)
  | n+1,ts => do
    let (x,tail) ← input ts
    if let some rest := take [.rb] tail then return ([x],rest)
    let (xs,rest) ← values n (← take [.comma] tail)
    return (x::xs,rest)


def declarations : Nat → List String → Reader (List Input × List Lexeme)
  | 0,_,_ => none
  | _+1,_,ts@(⟨.word "Promise",_⟩ :: _) => some (([],[]),ts)
  | n+1,names,ts => do
    let ⟨.word kind,_⟩ :: rest := ts | none
    guard (kind == "let" || kind == "var")
    let (x,rest) ← variableId rest
    guard (!names.contains x && !["v","error","settled","resolution","winner","fulfillables",
      "rejections"].contains x)
    let (v,rest) ← input (← take [.eq] rest)
    let ((vs,xs),rest) ← declarations n (x::names) (← take [.semi] rest)
    let refs : List Lexeme := if xs.isEmpty then [.word x] else .word x :: .comma :: xs
    return ((v::vs,refs),rest)

end JsProof.Test262.AsyncPromiseMixed
