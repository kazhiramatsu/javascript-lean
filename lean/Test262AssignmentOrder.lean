import Test262AssignmentOrderLaws

/-!
Whole-script certificates for callable and bound forms. The bound form
is restricted to sloppy Scripts. The others require both modes in the
source adapter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

def Program.run (strict : Bool) (p : Program) : Option World := do
  guard ((strict && p.kind.boundOnly) = false)
  let h ← initial
  let (input,t) ← prepare h p.kind
  let z ← execute strict p input t
  guard (compareLog z p.expected)
  return z

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true
def Program.withScope (p : Program) := p.kind.boundOnly && p.check false

def Passed (strict : Bool) (p : Program) (z : World) : Prop :=
  (strict && p.kind.boundOnly) = false ∧
  ∃ h input t, initial = some h ∧ prepare h p.kind = some (input,t) ∧
    Ordered strict p input t z ∧ Compared z p.expected

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,mode,rest⟩ := unpack ok
    obtain ⟨_,setup,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,source_,rest⟩ := unpack rest
    obtain ⟨_,exec,rest⟩ := unpack rest
    obtain ⟨_,observed,done⟩ := unpack rest
    cases done
    have valid_ : (strict && p.kind.boundOnly) = false := by
      cases hit : strict && p.kind.boundOnly with
      | false => rfl
      | true => rw [hit] at mode;cases mode
    exact ⟨valid_,_,_,_,setup,source_,execute_iff.mp exec,compare_iff.mp (guarded observed)⟩
  · rintro ⟨mode,_,_,_,setup,source_,exec,observed⟩
    rw [mode]
    refine repack (x := ()) rfl (repack setup (repack source_ (repack (execute_iff.mpr exec) ?_)))
    rw [compare_iff.mpr observed]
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


theorem passWith {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.withScope = true) : Pass false (script false src) := by
  rw [Program.withScope,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.2

theorem no_strict_with (bound : p.kind.boundOnly = true) : p.check true = false := by
  rw [Program.check,Program.run,bound]
  rfl
end JsProof.Test262.AssignmentOrder
