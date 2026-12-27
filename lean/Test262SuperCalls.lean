import Test262SuperCallsForeign

/-!
Script mode does not change class strictness. The ordinary parent has
no formal parameters. Mapping its arguments object can therefore have
no effect on the observed initial data entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

def Program.run (_strict : Bool) : Program → Option World
  | .failed f want => f.test want
  | .replace what => what.test
  | .forward data => data.test
  | .otherRealm expected => foreign expected

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_strict : Bool) : Program → World → Prop
  | .failed f want => f.Passed want
  | .replace what => what.Passed
  | .forward data => data.Passed
  | .otherRealm expected => Foreign expected

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | failed => exact failed_iff
  | replace => exact observed_iff
  | forward => exact forward_iff
  | otherRealm => exact foreign_iff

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
end JsProof.Test262.SuperCalls
