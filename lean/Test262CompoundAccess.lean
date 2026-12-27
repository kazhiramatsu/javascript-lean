import Test262CompoundAccessRead
import Test262CompoundAccessObservations

/-!
Whole-script success ties every constructor assertion and every
post-state observation to a single execution in the actual mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

inductive Passed (strict : Bool) : Program → World → Prop where
  | errors : PassedTrials strict initial trials h → Passed strict (.errors trials none) h
  | repeated : PassedTrials strict initial trials h →
      Repetition.Passed strict h part t → Passed strict (.errors trials (some part)) t
  | conversion : ConversionTrial.Passed strict trial t → Passed strict (.conversion trial) t

variable {strict : Bool} {h : World} {p : Program}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    cases p with
    | conversion => exact .conversion (conversion_iff.mp ok)
    | errors trials part =>
      rw [Program.run] at ok
      obtain ⟨_,first,done⟩ := unpack ok
      cases part with
      | none => cases done; exact .errors (trials_iff.mp first)
      | some => exact .repeated (trials_iff.mp first) (repetition_iff.mp done)
  · intro proof
    cases proof with
    | errors first => rw [Program.run]; exact repack (trials_iff.mpr first) rfl
    | repeated first done =>
      rw [Program.run]; exact repack (trials_iff.mpr first) (repetition_iff.mpr done)
    | conversion test => exact conversion_iff.mpr test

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
end JsProof.Test262.CompoundAccess
