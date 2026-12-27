import Test262DeleteLaws

/-!
Source-level receipts require actual evaluation and the exact
assert.throws result for both modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (constant require_eq)
open CompoundEnv (referenceError referenceMatch)
open AssignmentProperty (Layout declare)

def Passed (strict : Bool) (p : Program) (h : World) : Prop :=
  ∃ plan exit, p.code.plan strict = some plan ∧ plan.Deletes (exit,h) ∧
    accepts p.expected exit h = true

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨plan,setup,ok⟩ := unpack ok
    obtain ⟨⟨exit,_⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,check,done⟩ := unpack ok
    cases done
    exact ⟨_,_,setup,Deletion.run_iff.mp ran,guarded check⟩
  · rintro ⟨_,_,setup,ran,check⟩
    refine repack setup (repack (Deletion.run_iff.mpr ran) ?_)
    dsimp only
    rw [check]
    rfl

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.Delete
