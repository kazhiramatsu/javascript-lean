import Test262UpdateAccessKey
import Test262UpdateAccessArguments

/-!
Whole-script certificates for both modes. The two assert.throws calls
execute in order and in one heap, with no intervening reset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Property (Hooks Expression Raw Location)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)


def Program.run (strict : Bool) : Program → Option World
  | .errors first second => do
    let h ← first.check strict CompoundAccess.initial
    second.check strict h
  | .checkedKey n op => testKey strict n op
  | .missing x op => UpdateAccess.missing strict x op
  | .arguments test => test.check strict

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

inductive Passed (strict : Bool) : Program → World → Prop where
  | errors {first second : Trial} : first.Passed strict CompoundAccess.initial h →
      second.Passed strict h t → Passed strict (.errors first second) t
  | checkedKey : KeyObserved strict n op t → Passed strict (.checkedKey n op) t
  | missing : Missing strict x op t → Passed strict (.missing x op) t
  | arguments {test : Args} : test.Passed strict t → Passed strict (.arguments test) t

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    cases p with
    | errors =>
      rw [Program.run] at ok
      obtain ⟨_,first,second⟩ := unpack ok
      exact .errors (trial_iff.mp first) (trial_iff.mp second)
    | checkedKey => exact .checkedKey (testKey_iff.mp ok)
    | missing => exact .missing (missing_iff.mp ok)
    | arguments => exact .arguments (Args.check_iff.mp ok)
  · intro ok
    cases ok with
    | errors first second => rw [Program.run]; exact repack (trial_iff.mpr first) (trial_iff.mpr second)
    | checkedKey done => exact testKey_iff.mpr done
    | missing done => exact missing_iff.mpr done
    | arguments done => exact Args.check_iff.mpr done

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
end JsProof.Test262.UpdateAccess
