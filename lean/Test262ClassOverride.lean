import Test262ClassOverrideNull

/-!
Source judgment for successful class definition with ordinary inherited
properties, and execution of the derived default constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)

def Program.run (_ : Bool) : Program → Option World
  | .inherit target _ n expected => trial target n expected
  | .parentNull p => p.run

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_ : Bool) : Program → World → Prop
  | .inherit target msg n expected,t => Overrode target msg n expected t
  | .parentNull p,t => PassedNull p t

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | inherit _ _ _ _ => exact trial_iff
  | parentNull _ => exact null_iff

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
end JsProof.Test262.ClassOverride
