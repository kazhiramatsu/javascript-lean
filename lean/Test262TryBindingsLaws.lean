import Test262TryBindingsCall

/-!
For every lexical input, inner declarations supersede parameters, which supersede the outer closure's cell. Property lookup reaches a fresh object and a pristine Object.prototype. The two access paths each leave the heap unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryBindings
open JsProof.Values (Datum)
open ParameterScope (Resolves variables)
open GeneratorMeta (unpack repack)

theorem binding_iff {h t i v} :
    Called .binding i h v t ↔ h = t ∧
      ∃ r, Resolves h.extra "x" variables r ∧
        h.extra.slot r "x" = some (some (.value v)) := by
  rw [called_iff,access]
  constructor
  · intro ok
    obtain ⟨a,read,hit⟩ := unpack ok
    cases hit
    exact ⟨rfl,ParameterScope.invoked_iff.mp read⟩
  · rintro ⟨rfl,path⟩
    exact repack (ParameterScope.invoked_iff.mpr path) rfl

theorem property_iff {h t i v} :
    Called .property i h v t ↔
    Objects.Get noGetter h i key (.object i) 2 (.normal (.primitive v),t) := by
  rw [called_iff,access,Objects.get_iff]
  constructor
  · intro ok
    obtain ⟨⟨status,z⟩,read,hit⟩ := unpack ok
    cases status with
    | normal x =>
      cases x with
      | primitive a => cases hit; exact read
      | _ => cases hit
    | _ => cases hit
  · intro hit
    exact repack hit rfl

theorem inner_wins (p : Program) (x : Datum) (set : p.inner = some x) :
    Called .binding 1 p.heap x p.heap := by
  rw [binding_iff]
  refine ⟨rfl,.parameter,.parent ?_ (.here (cell := some (.value x)) ?_),?_⟩
  · change (setup p).slot .variable "x" = none
    unfold setup
    rw [set]
    cases p.outer <;> cases p.parameter <;> rfl
  all_goals
    change (setup p).slot .parameter "x" = _
    unfold setup
    rw [set]
    exact ParameterScope.Store.put_here .. 

theorem parameter_wins (p : Program) (x : Datum)
    (noInner : p.inner = none) (set : p.parameter = some x) :
    Called .binding 1 p.heap x p.heap := by
  rw [binding_iff]
  refine ⟨rfl,.parameter,.parent ?_ (.here (cell := some (.value x)) ?_),?_⟩
  · change (setup p).slot .variable "x" = none
    unfold setup
    rw [noInner,set]
    cases p.outer <;> rfl
  all_goals
    change (setup p).slot .parameter "x" = _
    unfold setup
    rw [noInner,set]
    exact ParameterScope.Store.put_here ..

theorem inherited (p : Program) (x : Datum)
    (noInner : p.inner = none) (noParam : p.parameter = none) (set : p.outer = some x) :
    Called .binding 1 p.heap x p.heap := by
  rw [binding_iff]
  refine ⟨rfl,.global,.parent ?_ (.parent ?_ (.here (cell := some (.value x)) ?_)),?_⟩
  all_goals unfold Program.heap setup;rw [noInner,noParam,set];rfl

theorem field_read (p : Program) (x : Datum) (set : p.field = some x) :
    Called .property 1 p.heap x p.heap := by
  rw [property_iff]
  refine ⟨some ⟨1,.fresh (.primitive x)⟩,.own (o := literal p.field) rfl ?_,.data⟩
  rw [set];rfl

theorem absent (p : Program) (noneHere : p.field = none) :
    Called .property 1 p.heap .undef p.heap := by
  rw [property_iff]
  refine ⟨none,.parent (o := literal p.field) (j := 0) rfl ?_ rfl
    (.missing (o := {}) rfl rfl rfl),.absent⟩
  rw [noneHere];rfl

theorem unchanged {p : Program} {v t} (ok : Called p.origin 1 p.heap v t) : p.heap = t := by
  cases kind : p.origin with
  | binding =>
    rw [kind] at ok
    exact (binding_iff.mp ok).1
  | property =>
    rw [kind] at ok
    cases which : p.field with
    | none => exact (TryFlow.Called.deterministic (absent p which) ok).2
    | some a => exact (TryFlow.Called.deterministic (field_read p a which) ok).2

end JsProof.Test262.TryBindings
