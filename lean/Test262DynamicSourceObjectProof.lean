import Test262DynamicSourceObject

/-!
The caller uses its own promise intrinsics even when the host supplies
a module source from a different realm. The same certificate covers
any opaque host identity and arbitrary linking and evaluation code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSourceObject
open DynamicActive (Enters)
open Modules (File)

def check (strict : Bool) : List File → Bool
  | [root] =>
    match decode root.source with
    | none => false
    | some p => p.allowed strict
  | _ => false

structure Obtained (strict : Bool) (source : String) (p : Program) : Prop where
  parsed : Reads strict source p
  reached : Enters strict p.form
  ran : p.script strict = some (p.snapshot strict)
  issued : (p.snapshot strict).declarations.entered = [.source p.specifier]
  name : Modules.Parse.ascii p.specifier = some "<module source>"
  request : (p.snapshot strict).batch.requests = [⟨0,.literal p.specifier,p.specifier,[]⟩]
  pending : (p.snapshot strict).batch.tasks.lookup 0 = some (.pending [])
  assertions : ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected
  completion : (p.snapshot strict).result = p.form.completion 0
  response : ∀ (σ : Type) (api : DynamicSource.Host σ) (s : σ) (id : Nat),
    deliver api s id (p.snapshot strict).batch = some (resolved id,s)
  fulfilled : ∀ id, (resolved id).fresh = 1 ∧
    (resolved id).lookup 0 = some (.settled (.fulfilled (.object id))) ∧
    (resolved id).queue = [] ∧ (resolved id).unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root p, files = [root] ∧ Obtained strict root.source p

theorem accepted {source p strict} (read : decode source = some p)
    (h : p.allowed strict = true) : Obtained strict source p := by
  have done := step p strict h
  have allowed := h
  simp only [DynamicLiteral.Program.allowed,DynamicLiteral.Phase.admits,Bool.and_eq_true_iff] at h
  obtain ⟨⟨entered,correct⟩,name⟩ := h
  exact ⟨decoded strict read,(DynamicActive.enabled_iff _ _).mp entered,done,rfl,
    of_decide_eq_true name,rfl,rfl,DynamicActive.with_pass _ correct,rfl,
    fun _ api s id => delivers allowed api s id,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem sound {strict files} (h : check strict files = true) : Pass strict files := by
  unfold check at h
  split at h
  next root =>
    split at h
    next => contradiction
    next p read => exact ⟨root,p,rfl,accepted read h⟩
  next => contradiction

theorem both {files} (h : check true files = true) : ∀ strict, Pass strict files := by
  intro strict
  unfold check at h
  split at h
  next root =>
    split at h
    next => contradiction
    next p read =>
      simp only [DynamicLiteral.Program.allowed,DynamicLiteral.Phase.admits,Bool.and_eq_true_iff] at h
      refine ⟨root,p,rfl,accepted read ?_⟩
      simp only [DynamicLiteral.Program.allowed,DynamicLiteral.Phase.admits,Bool.and_eq_true_iff]
      exact ⟨⟨DynamicActive.sloppy_allowed h.1.1 strict,h.1.2⟩,h.2⟩
  next => contradiction

end JsProof.Test262.DynamicSourceObject
