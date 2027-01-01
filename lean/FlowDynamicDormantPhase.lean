import FlowDynamicDormantFile

/-! The stored import phase is fixed by parsing. It does not require
    a resolvable module, or even a host implementing that phase. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDormantComposition
open DynamicDormant (Env Request Phase Place Closure Command Host initial environment prelude)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicDormant (parseWith expect)

def Phased.Observes (phase : Phase) (strict : Bool) (source : String) (closure : Bool) : Prop :=
  ∃ ts p, Runtime.Lex.Scanned true true (bytes source) ts ∧
    parseWith phase ts = some p ∧ Normal strict p ∧
    (p.final strict).completion = expect closure strict p.id

variable {phase : Phase} {strict closure : Bool} {source : String}

theorem Phased.observes_iff :
    Phased.Observes phase strict source closure ↔
      DynamicDormant.Phased.Observes phase strict source closure := by
  constructor
  · rintro ⟨ts,p,scan,read,h,ok⟩
    exact ⟨ts,p,scan,read,⟨DynamicDormant.exact_phase read,normal_iff.mp h,rfl,rfl⟩,ok⟩
  · rintro ⟨ts,p,scan,read,h,ok⟩
    exact ⟨ts,p,scan,read,normal_iff.mpr h.normal,ok⟩

theorem Phased.measured (h : DynamicDormant.Phased.predicts phase source closure = true) :
    ∀ strict, Phased.Observes phase strict source closure :=
  fun mode => Phased.observes_iff.mpr (DynamicDormant.Phased.measured h mode)

theorem Phased.Observes.effects (h : Phased.Observes phase strict source closure) {σ : Type}
    (host : Host σ) (x : σ) :
    ∃ ts p, Runtime.Lex.Scanned true true (bytes source) ts ∧
      parseWith phase ts = some p ∧ p.body.phase = phase ∧
      Trace host (p.code strict) (initial strict,x) (p.final strict,x) ∧
      (p.final strict).entered = [] ∧
      (p.final strict).completion = expect closure strict p.id ∧
      (p.final strict).functions =
        (environment strict p.duplicate).functions ++ [⟨strict,some (p.form,p.body)⟩] := by
  obtain ⟨ts,p,scan,read,ready,result⟩ := h
  exact ⟨ts,p,scan,read,DynamicDormant.exact_phase read,ready.run host x,ready.dormant,
    result,(p.stored strict).1⟩

end JsProof.Test262.DynamicDormantComposition
