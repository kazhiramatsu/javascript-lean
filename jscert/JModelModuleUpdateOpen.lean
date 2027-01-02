import Test262DynamicUpdate
import FlowModuleLiveLoader

/-!
Creating each namespace starts with the empty environment. The actual
link result and plan must agree with the singleton order. A missing
then export and the stored namespace value are checked independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateOpen
open Test262 Test262.DynamicUpdate
open ModuleLive (Env UnitSource database namespaceKey)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {u : UnitSource} {s : Env} {owner key : String}
  {db : Modules.Table} {value : ModuleLive.V}

def Open (u : UnitSource) (s : Env) :=
  let db := database [u]
  Modules.admissible (ModuleLive.record u.code) = true ∧
    Modules.link db u.name = some .ready ∧
    Runs machine (ModuleLiveComposition.instantiate db [u]) [] () s ∧
    ModuleLive.plan [u] u.name = some [u] ∧
    ModuleLive.lookup db u.name "then" = some .absent ∧
    ModuleLive.get s ⟨u.name,namespaceKey⟩ = some (.value (.space u.name))

theorem open_iff : Open u s ↔ link u = some s := by
  unfold Open link
  dsimp only
  rw [Flow.Linear.runs_iff,ModuleLiveComposition.instantiate_eq]
  constructor
  · rintro ⟨valid,ready,created,steps,noThen,ns⟩
    have init : ModuleLive.instantiate (database [u]) [u] = some s := by
      cases h : ModuleLive.instantiate (database [u]) [u] with
      | none => rw [h] at created; cases created
      | some _ => rw [h] at created; cases created; rfl
    refine bind_some_iff.mpr ⟨(),by rw [valid];rfl,?_⟩
    refine bind_some_iff.mpr ⟨_,ready,?_⟩
    refine bind_some_iff.mpr ⟨_,init,?_⟩
    refine bind_some_iff.mpr ⟨_,steps,?_⟩
    refine bind_some_iff.mpr ⟨(),by rw [single,decide_eq_true (And.intro rfl rfl)];rfl,?_⟩
    refine bind_some_iff.mpr ⟨(),by rw [decide_eq_true noThen];rfl,?_⟩
    exact bind_some_iff.mpr ⟨(),by rw [decide_eq_true ns];rfl,rfl⟩
  · intro h
    have l := linked (u := u) h
    obtain ⟨_,_,h⟩ := bind_some_iff.mp h
    obtain ⟨status,lk,h⟩ := bind_some_iff.mp h
    cases status with
    | missing | ambiguous | invalid => cases h
    | ready =>
      obtain ⟨_,_,h⟩ := bind_some_iff.mp h
      obtain ⟨g,steps,h⟩ := bind_some_iff.mp h
      obtain ⟨_,singlePlan,_⟩ := bind_some_iff.mp h
      rw [singleton (u := u) (DynamicArgument.guard_ok singlePlan)] at steps
      exact ⟨l.bindings,lk,by rw [l.instantiated];rfl,steps,l.nonThenable,l.namespaceObject⟩

def Member (db : Modules.Table) (owner key : String) (s : Env) (v : ModuleLive.V) :=
  Runs machine (ModuleLiveComposition.member db key (.space owner)) s (.value v) s

theorem member_iff : Member db owner key s value ↔
    ModuleLive.member db s key (.space owner) = some (.value value) := by
  rw [Member,Flow.Linear.runs_iff,ModuleLiveComposition.member_eq]
  cases ModuleLive.member db s key (.space owner) with
  | none => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | some _ => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

end JsProof.JSCert.Registered.UpdateOpen
