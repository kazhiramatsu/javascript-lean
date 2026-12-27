import Test262DeleteOrdinaryObserve

/-!
The three manifest profiles share semantics. A single-mode certificate
claims only the selected mode. Rejection of another check is not a
specification of its runtime behavior.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

def Program.run (strict : Bool) (p : Program) : Option World := do
  let h ← p.setupHeap strict
  let t ← p.placement.run strict p.ref h
  guard (DeleteOrdinary.checks strict t p.checks)
  return t

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true
def Program.sloppy (p : Program) := p.check false && !p.check true
def Program.strictOnly (p : Program) := p.check true && !p.check false

def Passed (strict : Bool) (p : Program) (z : World) : Prop :=
  ∃ h, Prepared strict p h ∧ p.placement.Observed strict p.ref h z ∧ checks strict z p.checks = true

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,setup,ok⟩ := unpack ok
    obtain ⟨_,run,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    exact ⟨_,setup_iff.mp setup,placed_iff.mp run,guarded eq⟩
  · rintro ⟨_,setup,run,eq⟩
    refine repack (setup_iff.mpr setup) (repack (placed_iff.mpr run) ?_)
    rw [eq];rfl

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

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.sloppy = true) : Pass false (script false src) := by
  rw [Program.sloppy,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass true (script true src) := by
  rw [Program.strictOnly,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1
end JsProof.Test262.DeleteOrdinary
