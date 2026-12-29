import Test262GeneratorAwaitRead
import Test262GeneratorAwaitStatic
import Test262GeneratorAwaitNested
import Test262Reflexivity

/-!
The compact check compares source integers. Equality suffices for
SameValue on the represented numerical observations. The soundness
theorem lifts it to actual calls, lexical reads, and global writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorAwait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def both : Program → Bool
  | .call x y | .nested _ x y => x == y
  | .named _ => true
  | .reference _ n a b => n == a && n == b
  | .implicit _ => false

def sloppy : Program → Bool
  | .implicit _ => true
  | _ => false

def Executes (strict : Bool) : Program → Prop
  | .call n x => identity strict (num n) = some (num x)
  | .nested star n x => observation star strict (num n) = some (num x)
  | .named star =>
    binding star = some (complete (StaticArrow.prepare LiteralMethod.initial) (named star).heap) ∧
      (named star).heap.extra.events = [] ∧
      LiteralMethod.read (named star).heap "await" = none
  | .reference kind n a b =>
    reference kind (num n) = some ⟨num a,num b,phases kind⟩
  | .implicit x =>
    strict = false ∧ implicitWrite (num x) = some (inserted (num x)) ∧
      LiteralMethod.own (inserted (num x)) LiteralMethod.globalId (key "yield") =
        some (.data (num x) true true true)

theorem checked {p : Program} (ok : both p = true) (strict : Bool) : Executes strict p := by
  cases p with
  | call x y =>
    cases (Nat.eq_of_beq_eq_true (show (x == y) = true from ok))
    exact applied _ _
  | nested star x y =>
    cases (Nat.eq_of_beq_eq_true (show (x == y) = true from ok))
    exact synchronous _ _ _
  | named star =>
    obtain ⟨bound,quiet,clear,_⟩ := untouched star
    exact ⟨bound,quiet,clear⟩
  | reference k n a b =>
    rw [both,Bool.and_eq_true] at ok
    cases Nat.eq_of_beq_eq_true (show (n == a) = true from ok.1)
    cases Nat.eq_of_beq_eq_true (show (n == b) = true from ok.2)
    exact order _ _
  | implicit => cases ok

theorem only {p : Program} (ok : sloppy p = true) : Executes false p ∧ ¬ Executes true p := by
  cases p <;> try cases ok
  exact ⟨⟨rfl,loose _⟩,fun h => Bool.noConfusion h.1⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Executes strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : both p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,checked yes mode⟩

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : sloppy p = true) : Pass false (script false src) :=
  ⟨_,_,lexedWith lexAll bind comment lex false,read,(only yes).1⟩

end JsProof.Test262.GeneratorAwait
