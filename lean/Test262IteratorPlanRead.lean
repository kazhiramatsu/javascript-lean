import Test262IteratorPlanClasses

/-!
The parser binds each variable and setup to its immediately following
operation. It distinguishes the invocation protected by assert.throws
from the preceding construction. An arrow body is checked completely
even when the iterator stops before entering the callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open Iteration (Demand Record)

namespace Read

def count : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 32 then some (n,t) else none
  | _ => none

def arrow : Reader Callback := fun t => do
  if let some t := take [.lp,.rp,.arrow] t then
    if let some t := take [.lc,.rc] t then return (.empty,t)
    if let some t := take [.lb,.rb] t then return (.emptyArray,t)
    let (d,t) ← datum t
    return (.constant d,t)
  if let some t := take [.lp,.word "a",.comma,.word "b",.rp,
      .arrow,.word "a",.plus,.word "b"] t then
    return (.sum,t)
  let (x,t) ← localName t
  let t ← take [.arrow] t
  if let some t := take [.lb,.word x,.rb] t then return (.wrap,t)
  return (.identity,← take [.word x] t)

def args (m : Method) : Reader Apply := fun t => do
  match m with
  | .drop | .take =>
    let (n,t) ← count t
    return (⟨m,.limit n⟩,← take [.rp] t)
  | .toArray => return (⟨m,.noArgs⟩,← take [.rp] t)
  | _ =>
    let (f,t) ← arrow t
    if let some u := take [.comma] t then
      guard (decide (m = .reduce))
      let (d,u) ← datum u
      return (⟨m,.callable f (some d)⟩,← take [.rp] u)
    return (⟨m,.callable f none⟩,← take [.rp] t)

def invocation : Reader Apply := fun t => do
  let (x,t) ← word (← take [.dot] t)
  args (← Method.ofName x) (← take [.lp] t)

def borrow : Reader (Datum × Apply) := fun t => do
  let (x,t) ← word (← take [.word "Iterator",.dot,.word "prototype",.dot] t)
  let m ← Method.ofName x
  let (v,t) ← datum (← take [.dot,.word "call",.lp,.lc,.word "next",.colon] t)
  let t ← endObject t
  let t ← if m = .toArray then some t else take [.comma] t
  let (a,t) ← args m t
  return ((v,a),t)

def setup : Reader Setup := fun t => do
  if let some ((v,a),t) := borrow t then return (.borrowed v a,t)
  let (x,t) ← word (← take [.word "new"] t)
  guard (className x)
  let t ← take [.lp,.rp] t
  if let some (a,t) := invocation t then return (.chained x a,t)
  return (.instance x,t)

def expect (operation : Reader α) : Reader (α × Option String) := fun t => do
  if let some u := take [.word "assert",.dot,.word "throws",.lp] t then
    let (e,u) ← error u
    let (p,u) ← operation (← take [.comma,.word "function",.lp,.rp,.lc] u)
    return ((p,some e),← take [.semi,.rc,.rp,.semi] u)
  let (p,t) ← operation t
  return ((p,none),← take [.semi] t)

def invoke (x : String) : Reader (Option Apply) := fun t => do
  let t ← take [.word x] t
  if let some t := take [.dot,.word "next",.lp,.rp] t then return (none,t)
  let (a,t) ← invocation t
  return (some a,t)

def binding : Tokens → Binding × Tokens
  | ⟨.word "let",_,_⟩::t => (.mutable,t)
  | ⟨.word "const",_,_⟩::t => (.constant,t)
  | t => (.update,t)

def repeated : Reader (String × Apply) := fun t => do
  let (x,t) ← localName t
  let (a,t) ← invocation t
  return ((x,a),t)

def observe : Reader Command := fun t => do
  if let some (((v,a),e),t) := expect borrow t then return (.observe (.borrowed v a) e,t)
  if let some (((x,a),e),t) := expect repeated t then return (.observe (.again x a) e,t)
  let (b,t) := binding t
  let (x,t) ← localName t
  let (setup,t) ← setup (← take [.eq] t)
  let ((call,e),t) ← expect (invoke x) (← take [.semi] t)
  return (.observe (.fresh b x setup call) e,t)

def command : Reader Command := fun t => do
  if let some t := take [.word "let",.word "returnCalls",.eq,.decimal 0,.semi] t then
    return (.counter,t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,
      .word "returnCalls",.comma] t then
    let (n,t) ← count t
    if let some u := take [.comma] t then
      let (_,u) ← text u
      return (.calls n,← take [.rp,.semi] u)
    return (.calls n,← take [.rp,.semi] t)
  declare t <|> observe t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd :: (← commands n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let cmds ← Read.commands 32 ts
  guard (cmds.any (fun cmd => match cmd with | .observe .. => true | _ => false))
  return ⟨cmds⟩
end JsProof.Test262.IteratorPlan
