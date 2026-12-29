import Test262AsiStatement

/-!
Only an explicit token produces an empty statement in statement position.
The empty tail of a list is the neutral element of sequence. A pending
else is consumed by the innermost eligible statement.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Read

def sequence (one : Reader Stmt) (block : Bool) : Nat → Reader Stmt
  | 0,_ => none
  | _+1,[] => if block then none else some (.empty,[])
  | _+1,⟨.rc,_⟩::t => if block then some (.empty,t) else none
  | fuel+1,ts => do
    let (first,t) ← one ts
    let (rest,t) ← sequence one block fuel t
    return (.sequence first rest,t)

def exprStmt : Reader Stmt := fun ts => do
  let (e,t) ← expression ts
  let (stop,t) ← finish .expression t
  return (.expr e stop,t)

def iteration (inner : Control → Reader Stmt) (c : Control) (name : Option String) :
    Reader Stmt := fun ts => do
  guard (!name.any c.labels.contains)
  let (h,t) ← header ts
  let (body,t) ← inner (c.loop name) t
  return (.loop name h body,t)

def item (inner : Control → Reader Stmt) (c : Control) : Reader Stmt
  | ⟨.semi,_⟩::t => some (.empty,t)
  | ⟨.lc,_⟩::t => sequence (inner c) true 48 t
  | ⟨.word "var",_⟩::t => do
    let ((xs,style),t) ← bindings 8 t
    let (stop,t) ← finish style t
    return (.vars xs stop,t)
  | ⟨.word "if",_⟩::t => do
    let (e,t) ← parenthesized t
    let (yes,t) ← inner c t
    if let some t := take [.word "else"] t then
      let (no,t) ← inner c t
      return (.choose e yes no,t)
    return (.choose e yes .empty,t)
  | ⟨.word "for",_⟩::t => iteration inner c none t
  | ⟨.word "do",_⟩::t => do
    let (body,t) ← inner (c.loop none) t
    let (test,t) ← parenthesized (← take [.word "while"] t)
    let (stop,t) ← finish .afterDo t
    return (.after body test stop,t)
  | ⟨.word "break",_⟩::t => jump c false t
  | ⟨.word "continue",_⟩::t => jump c true t
  | ⟨.word "throw",_⟩::t => failure t
  | ⟨.word "assert",_⟩::t => do assertion (← take [.dot] t)
  | ts => do
    if let some (name,t) := label ts then
      if let some u := take [.colon] t then
        if let some v := take [.word "for"] u then return ← iteration inner c (some name) v
        guard (!c.labels.contains name)
        return ← exprStmt u
    exprStmt ts

def statement : Nat → Control → Reader Stmt
  | 0,_,_ => none
  | n+1,c,ts => item (statement n) c ts

end Read

def parse (ts : Tokens) : Option Stmt := do
  let (program,[]) ← Read.sequence (Read.statement 16 {}) false 64 ts | none
  return program

theorem no_empty_insertion {ts stop us} (ok : finish .mandatory ts = some (stop,us)) :
    ∃ b, ts = ⟨.semi,b⟩ :: us := (mandatory_written ok).2

theorem empty_requires_separator (inner : Control → Reader Stmt) (c : Control) (b : Bool)
    (rest : Tokens) : Read.item inner c (⟨.semi,b⟩::rest) = some (.empty,rest) := rfl

end JsProof.Test262.Asi
