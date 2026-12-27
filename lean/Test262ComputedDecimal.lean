import Test262ComputedDecimalName

/-!
Only direct bracket keys, their explicit String forms, and bare
numeric accessor names may receive a decimal-to-string conversion.
Returning or assigning a decimal as a value is deliberately excluded
from this lowering. All other tokens keep their kind and ASI flag.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.DecimalKeys
open Values Objects

inductive Position where
  | bracket
  | explicit
  | getter
  | setter
  deriving Repr, DecidableEq

def place : WithComputed.Tokens → Tokens → Option Position
  | ⟨.lb,_⟩::_,.plain ⟨.rb,_⟩::_ => some .bracket
  | ⟨.lp,_⟩::⟨.word "String",_⟩::⟨.lb,_⟩::_,.plain ⟨.rp,_⟩::.plain ⟨.rb,_⟩::_ =>
    some .explicit
  | ⟨.word "get",_⟩::_,.plain ⟨.lp,_⟩::_ => some .getter
  | ⟨.word "set",_⟩::_,.plain ⟨.lp,_⟩::_ => some .setter
  | _,_ => none

def lower (before : WithComputed.Tokens) : Tokens → Option WithComputed.Tokens
  | [] => some []
  | .plain t::ts => do return t :: (← lower (t::before) ts)
  | .decimal d line::ts => do
    let _ ← place before ts
    let key ← d.key
    let t : Simple := ⟨.text key,line⟩
    return t :: (← lower (t::before) ts)
  | _ => none

inductive Compiled : WithComputed.Tokens → Tokens → WithComputed.Tokens → Prop where
  | done : Compiled before [] []
  | plain : Compiled (t::before) ts out → Compiled before (.plain t::ts) (t::out)
  | decimal : place before ts = some pos → Fixed.Denotes d key →
      Compiled (⟨.text key,line⟩::before) ts out →
      Compiled before (.decimal d line::ts) (⟨.text key,line⟩::out)

theorem compiled {before ts out} (ok : lower before ts = some out) :
    Compiled before ts out := by
  induction ts generalizing before out with
  | nil => cases ok; exact .done
  | cons head tail ih =>
    cases head with
    | plain token =>
      rw [lower] at ok
      obtain ⟨rest,more,ok⟩ := splitBind ok
      cases ok
      exact .plain (ih more)
    | decimal d line =>
      rw [lower] at ok
      obtain ⟨whereAt,allowed,ok⟩ := splitBind ok
      obtain ⟨key,converted,ok⟩ := splitBind ok
      obtain ⟨rest,more,ok⟩ := splitBind ok
      cases ok
      exact .decimal allowed (Fixed.denotes converted) (ih more)
    | _ => cases ok

abbrev Program := WithComputed.Program

def parse (ts : Tokens) : Option Program := do
  let tokens ← lower [] ts
  let program ← WithComputed.parse tokens
  if ts.any Token.isDecimal = true ∧ program.statements ≠ [] then some program else none

theorem parsed {ts p} (ok : parse ts = some p) :
    ts.any Token.isDecimal = true ∧ p.statements ≠ [] ∧
    ∃ tokens, Compiled [] ts tokens ∧ WithComputed.parse tokens = some p := by
  rw [parse] at ok
  obtain ⟨tokens,done,ok⟩ := splitBind ok
  obtain ⟨program,read,ok⟩ := splitBind ok
  change (if ts.any Token.isDecimal = true ∧ program.statements ≠ [] then
    some program else none) = some p at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨yes.1,yes.2,tokens,compiled done,read⟩
  · cases ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts tokens p, LexedWith lexAll strict effective ts ∧ ts.any Token.isDecimal = true ∧
    Compiled [] ts tokens ∧ WithComputed.parse tokens = some p ∧
    p.statements ≠ [] ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨present,nonempty,_,translation,source⟩ := parsed read
  exact ⟨ts,_,p,lexedWith lexAll bind comment tokens strict,present,translation,
    source,nonempty,p.check_iff.mp ok⟩
end JsProof.Test262.Classes.DecimalKeys
