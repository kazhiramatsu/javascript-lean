import Test262Uint8GuardTerms

/-!
The preliminary identifier and literal scan only proposes the program. consume checks every token and forbids a line terminator immediately after throw or return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Uint8Store.Read (Parts str allocate same)
namespace Read

def has (name : String) (ts : Tokens) :=
  ts.any (fun t => decide (t.lexeme = .word name))

def numbers : Tokens → List Nat
  | [] => []
  | ⟨.number n,_⟩::ts => n :: numbers ts
  | _::ts => numbers ts

def argument : Tokens → Option Text
  | [] => none
  | ⟨.str s,_⟩::_ => some s
  | _::ts => argument ts

def candidate (ts : Tokens) : Option Program := do
  let m ← methods.find? (fun m => has m.key ts)
  if has "isConstructor" ts then
    let n := (numbers ts).headD 0
    guard (n ≤ 4096)
    return .construct m n
  if has "throwyToString" ts then
    let 0::1::n::_ := numbers ts | none
    guard (n ≤ 4096)
    return .rejectString m n
  if m.decoding then
    let (seed,tail) ← Uint8Store.Read.newTarget "target" ts
    return .detached m seed (← argument tail)
  let n::_ := numbers ts | none
  guard (n ≤ 4096)
  return .detached m (List.replicate n 0) []

def consume (restricted : Bool) : Parts → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,t::ts =>
    if t.lexeme = x ∧ ¬(restricted = true ∧ t.line = true) then
      consume (decide (x = .word "throw" ∨ x = .word "return")) xs ts
    else none
  | _::_,[] => none

theorem consumed {ts tail expected restricted} (ok : consume restricted expected ts = some tail) :
    ts.map Runtime.Token.lexeme = expected ++ tail.map Runtime.Token.lexeme := by
  induction expected generalizing ts restricted with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      rw [consume] at ok
      split at ok
      next yes => rw [List.map_cons,yes.1,ih ok,List.cons_append]
      · cases ok

end Read

def lex := BufferSlots.lex

def parse (ts : Tokens) : Option Program := do
  let p ← Read.candidate ts
  let [] ← Read.consume false (Read.terms p) ts | none
  return p

theorem parsed (hit : parse ts = some p) : ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at hit
  obtain ⟨q,_,rest⟩ := GeneratorMeta.unpack hit
  obtain ⟨suffix,consumed,done⟩ := GeneratorMeta.unpack rest
  cases suffix with
  | cons => cases done
  | nil =>
    have eq : some q = some p := done
    cases eq
    have seen := Read.consumed consumed
    rw [List.map_nil,List.append_nil] at seen
    exact seen

end JsProof.Test262.Uint8Guard
