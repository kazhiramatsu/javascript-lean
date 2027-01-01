import FlowDynamicDormantHistory

/-!
A single VM run against a host which always refuses is sufficient.
The declaration-only theorem lifts that run to every host, with the
same closure and Script completion and no host state changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDormantComposition
open DynamicDormant (Env Request Phase Place Closure Command Host initial environment prelude)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicDormant (expect Reads)

def refuse : Host Unit := fun _ _ => none

def Normal (strict : Bool) (p : DynamicDormant.Program) : Prop :=
  p.body.Grammar strict ∧
    Trace refuse (p.code strict) (initial strict,()) (p.final strict,())

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ p, Reads strict source p ∧ Normal strict p

def Observes (strict : Bool) (source : String) (closure : Bool) : Prop :=
  ∃ p, Reads strict source p ∧ Normal strict p ∧
    (p.final strict).completion = expect closure strict p.id

variable {strict closure : Bool} {source : String} {p : DynamicDormant.Program}

theorem Normal.run (h : Normal strict p) {σ : Type} (host : Host σ) (x : σ) :
    Trace host (p.code strict) (initial strict,x) (p.final strict,x) :=
  (h.2.independent (declaration_only strict p) host x).2

theorem Normal.dormant (h : Normal strict p) :
    (p.final strict).entered = [] := by
  rw [h.2.history,declaration_only]
  rfl

theorem normal_iff : Normal strict p ↔ DynamicDormant.Normal strict p := by
  constructor
  · intro h
    obtain ⟨stored,_,completion,_⟩ := p.stored strict
    exact ⟨h.1,fun host x => trace_iff.mp (h.run host x),stored,completion,h.dormant⟩
  · intro h
    exact ⟨h.grammar,trace_iff.mpr (h.unused refuse ())⟩

theorem pass_iff : Pass strict source ↔ DynamicDormant.Pass strict source := by
  constructor
  · rintro ⟨_,read,h⟩; exact ⟨_,read,normal_iff.mp h⟩
  · rintro ⟨_,read,h⟩; exact ⟨_,read,normal_iff.mpr h⟩

theorem checked : Pass strict source ↔ DynamicDormant.check source = true :=
  pass_iff.trans DynamicDormant.pass_iff

theorem observes_iff :
    Observes strict source closure ↔ DynamicDormant.Observes strict source closure := by
  constructor
  · rintro ⟨_,read,h,ok⟩; exact ⟨_,read,normal_iff.mp h,ok⟩
  · rintro ⟨_,read,h,ok⟩; exact ⟨_,read,normal_iff.mpr h,ok⟩

theorem measured (h : DynamicDormant.predicts source closure = true) :
    ∀ strict, Observes strict source closure :=
  fun mode => observes_iff.mpr (DynamicDormant.measured h mode)

theorem Observes.effects (h : Observes strict source closure) {σ : Type}
    (host : Host σ) (x : σ) :
    ∃ code, Reads strict source code ∧
      Trace host (code.code strict) (initial strict,x) (code.final strict,x) ∧
      (code.final strict).entered = [] ∧
      (code.final strict).completion = expect closure strict code.id ∧
      (code.final strict).functions =
        (environment strict code.duplicate).functions ++ [⟨strict,some (code.form,code.body)⟩] := by
  obtain ⟨code,read,ready,result⟩ := h
  exact ⟨code,read,ready.run host x,ready.dormant,result,(code.stored strict).1⟩

end JsProof.Test262.DynamicDormantComposition
