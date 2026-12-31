import Test262IntlRoundMatrixSyntax

/-!
Read the option and expected-result tables in parallel. Unequal names,
extra columns, missing entries and prototype setters fail closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open IntlDecimalRound (Bag Cases)
open IntlDecimalRound.Read (localeStart languages systems)
open Intl.Options (ascii)
open PromiseMethod (Reader take)
open JsProof.Test262.Runtime (Lexeme)

def entry {α : Type} (read : Reader α) : Reader (Text × α)
  | ⟨.str name,_⟩::t => do
    guard (name ≠ ascii "__proto__")
    let (value,t) ← read (← take [.colon,.lc] t)
    return ((name,value),← take [.comma] t)
  | _ => none

def dict {α : Type} (read : Reader α) : Nat → List (Text × α) → Reader (List (Text × α))
  | _,acc,⟨.rc,_⟩::t => some (acc.reverse,t)
  | 0,_,_ => none
  | fuel+1,acc,t => do
    let (kv,t) ← entry read t
    dict read fuel (kv::acc) t

def column (m : Mode) (t : Tokens) : Option (Column × Tokens) := do
  let (xs,t) ← dict IntlRoundInput.rows 24 [] (← take [.str m.label,.colon,.lc] t)
  return (xs,← take [.comma] t)

def pop (k : Text) : Column → Option (Cases × Column)
  | [] => none
  | (a,items)::rest => if k = a then some (items,rest) else none

def align : Source → Column → Column → Column → Option Program
  | [],ms,ls,us => if ms.isEmpty && ls.isEmpty && us.isEmpty then some [] else none
  | kv::xs,ms,ls,us => do
    let (m,ms) ← pop kv.1 ms
    let (l,ls) ← pop kv.1 ls
    let (u,us) ← pop kv.1 us
    return ⟨kv.1,kv.2,m,l,u⟩::(← align xs ms ls us)

end JsProof.Test262.IntlRoundMatrix
