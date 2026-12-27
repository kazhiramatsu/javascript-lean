import Test262SuperPoisonArray

/-!
Require successful execution in both initial intrinsic layouts, with
and without the legacy configurable __proto__ property. Script strictness
cannot change any operation in these two fixed method forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout declare)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

def Program.run (annex : Bool) (p : Program) : Option World :=
  match p.probe with
  | .object source expected tag => methodTest ⟨annex,p.side⟩ p.message source expected tag
  | .array n expected => arrayTest ⟨annex,p.side⟩ p.message n expected

def LayoutPass (annex : Bool) (p : Program) (h : World) :=
  Installed ⟨annex,p.side⟩ p.message ∧
  match p.probe with
  | .object source expected tag => MethodPass ⟨annex,p.side⟩ p.message source expected tag h
  | .array n expected => ArrayPass ⟨annex,p.side⟩ p.message n expected h

def Program.check (_strict : Bool) (p : Program) :=
  (p.run false).isSome && (p.run true).isSome
def Program.both (p : Program) := p.check false

def Passed (_strict : Bool) (p : Program) := ∀ annex, ∃ w, LayoutPass annex p w

variable {strict : Bool} {p : Program} {h : World} {annex : Bool}

theorem run_iff : p.run annex = some h ↔ LayoutPass annex p h := by
  unfold LayoutPass Program.run
  constructor
  · intro ok
    refine ⟨installed ⟨annex,p.side⟩ p.message,?_⟩
    cases probe : p.probe <;> rw [probe] at ok
    · exact array_iff.mp ok
    · exact method_iff.mp ok
  · rintro ⟨_,ok⟩
    cases probe : p.probe <;> rw [probe] at ok
    · exact array_iff.mpr ok
    · exact method_iff.mpr ok

theorem layout_iff : (p.run annex).isSome = true ↔ ∃ w, LayoutPass annex p w := by
  constructor
  · intro ok
    cases hit : p.run annex with
    | none => rw [hit] at ok; cases ok
    | some w => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨w,proof⟩
    rw [run_iff.mpr proof];rfl

theorem check_iff : p.check strict = true ↔ Passed strict p := by
  rw [Program.check,Bool.and_eq_true,layout_iff,layout_iff]
  constructor
  · rintro ⟨a,b⟩
    exact fun | false => a | true => b
  · intro both
    exact ⟨both false,both true⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  exact ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  exact pass bind comment lex read checked
end JsProof.Test262.SuperPoison
