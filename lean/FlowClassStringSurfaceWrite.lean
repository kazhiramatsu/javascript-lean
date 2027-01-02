import FlowClassStringSurfaceTrial

/-! The strict deletion's exception and the sloppy Boolean are
    checked independently. Neither can succeed by losing the receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface.SurfaceFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringLocked.LockedFlow (data data_iff probe probe_iff delete_modes)
open StringLocked (Locked)
open StringMutation.MutationFlow (resolve resolve_effect requireObject object_iff inherited
  inherited_effect assign assign_iff)
open StringRaw.RawFlow (store store_iff)
open RegExpMatch.AccessFlow (load)
open Values (Text)

open StringLocked.LockedFlow (remove remove_effect)

def deletion (i : ObjectId) (k : Key) : Code Unit :=
  (remove false i k).bind fun sloppy =>
  (expectTrue (decide (sloppy = .normal false))).bind fun _ =>
  (remove true i k).bind fun strict => expectTrue (decide (strict = .typeError))

theorem deletion_iff {h i k v t} (ok : Locked h i k v) :
    Flow.Runs machine (deletion i k) h () t ↔ DeleteBranches h i k ∧ t = h := by
  obtain ⟨sloppy,strict⟩ := delete_modes ok
  have facts : DeleteBranches h i k := ⟨ok.delete.2.1,ok.delete.2.2,MethodFacts.native_instance,
    MethodFacts.separate_instance⟩
  have both : Flow.Runs machine (deletion i k) h () h :=
    .bind sloppy (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
      (.bind strict ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)))
  constructor
  · intro ran
    exact ⟨facts,congrArg Prod.snd (Option.some.inj
      ((Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp both)))⟩
  rintro ⟨_,rfl⟩
  exact both

def flags (i : ObjectId) (k : Key) (old : V) (w e c : Bool) : Code Unit :=
  (expectTrue (decide (w = false ∧ e = false ∧ c = false))).bind fun _ =>
    tryPlan i k old .length

theorem flags_iff {i k old w e c h t} : Flow.Runs machine (flags i k old w e c) h () t ↔
    w = false ∧ e = false ∧ c = false ∧ Tried h i k old .length t := by
  rw [flags,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,next⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨a,b,d⟩ := of_decide_eq_true ok
    exact ⟨a,b,d,tried_iff.mp next⟩
  rintro ⟨a,b,d,seen⟩
  exact ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true ⟨a,b,d⟩,rfl⟩,tried_iff.mpr seen⟩

theorem count_iff {h : World} {i k v t n} (ok : Locked h i k v) :
    Flow.Runs machine (expectTrue (decide (n = (0 : Nat)))) h () t ↔
    t = h ∧ ∀ ks, (∀ q, q ∈ ks → Properties.Enumerates h i q) →
      StringLocked.visits k ks = n := by
  rw [(Confirms.test ..).run,decide_eq_true_eq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,fun _ allowed => ok.count allowed⟩
  rintro ⟨rfl,all⟩
  exact ⟨(all [] (fun _ mem => by cases mem)).symm,rfl⟩

end JsProof.Test262.StringSurface.SurfaceFlow
