import Test262GlobalPrimitiveCases

/-!
Every admitted source form carries an effect witness for all handlers and descriptor-object prototypes in the supported script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)

variable {p : Program} {strict : Bool} {mode : Mode}

theorem effects (allowed : p.mode.allows strict = true) (checks : p.Agrees)
    (call : Calls (Option Text)) (proto : Option ObjectId) :
    ∃ t, Effect strict call proto p t := by
  cases p with
  | fields x w e c =>
    obtain ⟨fixed,fresh,commit,read⟩ := descriptor x proto
    exact ⟨_,fixed,fresh,commit,read call⟩
  | infinity tag finite nan =>
    obtain ⟨fixed,getN,positive,_⟩ := positive_infinity call
    exact ⟨numeric,rfl,fixed.load call,getN,positive⟩
  | refused x tag =>
    cases strict with
    | false => exact ⟨_,(root_fixed x).assign_iff.mpr rfl,(root_fixed x).load call⟩
    | true => cases allowed
  | removed x _ =>
    cases strict with
    | false => exact ⟨_,rfl,(root_fixed x).remove⟩
    | true => cases allowed
  | hidden x =>
    obtain ⟨ks,t,run⟩ := enumerated x
    exact ⟨t,ks,run⟩
  | missing v _ =>
    cases strict with
    | true => cases allowed
    | false =>
      have d := declared_fixed .undef .missing false
      exact ⟨_,d.assign_iff.mpr rfl,d.load call,initial_var _ _ _ call⟩
  | chain v _ =>
    cases strict with
    | true => cases allowed
    | false => exact ⟨_,chain (num v) .undef call⟩
  | throughAlias v =>
    cases strict with
    | false => cases allowed
    | true => exact ⟨_,alias_strict (num v) .undef call⟩
  | evaluated tag src =>
    obtain ⟨_,eq⟩ := checks
    rw [eq]
    exact ⟨_,(root_fixed .undef).load call,eval_var _,(direct_var strict call).2.1⟩

structure Runs (mode : Mode) (strict : Bool) (p : Program) : Prop where
  classified : p.mode = mode
  enabled : mode.allows strict = true
  checks : p.Agrees
  execution : ∀ call proto, ∃ t, Effect strict call proto p t

theorem approved_iff (yes : mode.allows strict = true) :
    approved mode p = true ↔ Runs mode strict p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun eq => ⟨eq.1,yes,eq.2,effects (eq.1.symm ▸ yes) eq.2⟩,
    fun ok => ⟨ok.classified,ok.checks⟩⟩

end JsProof.Test262.GlobalPrimitive
