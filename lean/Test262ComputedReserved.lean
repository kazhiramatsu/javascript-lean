import Test262ComputedReservedParse
import Test262ComputedReservedRun
import Test262Source

/-!
A successful declaration contributes an empty completion, so a preceding strict directive survives. Each successful assertion contributes undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedReserved
open Values (Text Datum Number)
open Objects
open Objects.Properties (Fields)
open ComputedOrder (Frame)

def check (p : Program) : Bool :=
  match start p.binding with
  | none => false
  | some (f,h) =>
    match run f h (others p.items) with
    | none => false
    | some answer => accepted p.test f answer

def Effects (p : Program) :=
  ∃ f h answer, start p.binding = some (f,h) ∧ Evaluation f h (others p.items) answer ∧
    accepted p.test f answer = true

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    rw [check] at ok
    cases init : start p.binding with
    | none => rw [init] at ok; cases ok
    | some pair =>
      obtain ⟨f,h⟩ := pair
      rw [init] at ok
      cases ran : run f h (others p.items) with
      | none => simp only [ran] at ok; cases ok
      | some answer =>
        simp only [ran] at ok
        exact ⟨f,h,answer,init,run_iff.mp ran,ok⟩
  · rintro ⟨f,h,answer,init,ran,good⟩
    simp only [check,init,ran.replay,good]

def finalExpression : Test → Option Datum
  | .declaration => none
  | .throws | .called _ => some .undef

def prior (strict : Bool) : Option Datum :=
  if strict then some (.text ((bytes "use strict").map Char.toNat)) else none

theorem last_statement (strict : Bool) (t : Test) :
    (finalExpression t <|> prior strict).getD .undef = completion strict t := by
  cases t <;> cases strict <;> rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Effects p ∧
    (finalExpression p.test <|> prior strict).getD .undef = completion strict p.test

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok,last_statement strict p.test⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok,_⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.ComputedReserved
