import JModelArrayIntrinsicRead

/-!
Reserve the five bindings in source order. Delete the publicly visible
Object.prototype.toString, keeping the intrinsic identity in the realm.
Subsequent calls resolve both Array.prototype.toString and its call
method before they evaluate the receiver.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V key)
open Test262.ObjectTag (World stringMethod)
open Test262.ObjectTag.TagFlow (Code bindName bound)
open Test262.ArrayIntrinsic (Reads Started boot objectProto arrayProto method callFn)
open Conversion (toStringKey)
open Flow.Linear (machine effect require require_iff)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
variable {h t : World}

def reserve : Code Unit :=
  (bindName false "proxyObj").bind fun _ =>
  (bindName false "proxy").bind fun _ =>
  (bindName false "revoke").bind fun _ =>
  (bindName true "revokeOnGet").bind fun _ =>
    bindName true "proxyTarget"

theorem reserved : effect reserve boot = ArrayIntrinsic.reserve.map receipt := by
  rw [reserve,ArrayIntrinsic.reserve]
  apply Flow.Linear.Framed.then_heap (bound ..)
  intro _
  apply Flow.Linear.Framed.then_heap (bound ..)
  intro _
  apply Flow.Linear.Framed.then_heap (bound ..)
  intro _
  apply Flow.Linear.Framed.then_heap (bound ..)
  intro _
  exact bound ..

def erase : Code Unit :=
  normal (Flow.OrdinaryAccess.remove objectProto toStringKey) fun yes =>
    require (yes = true) (.done ())

theorem removal {i k} (h : World) :
    Properties.delete h i k = Deletion.remove h i k := by
  unfold Properties.delete Deletion.remove
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Bind.bind,Option.bind]
    cases o.own k with
    | none => rfl
    | some d => cases d.configurable <;> rfl

theorem erase_iff : Runs machine erase h () t ↔
    Deletion.Removed h objectProto toStringKey (.normal true,t) := by
  rw [erase,normal_iff,← Deletion.remove_iff,← removal]
  constructor
  · rintro ⟨yes,_,step,check⟩
    obtain ⟨rfl,done⟩ := require_iff.mp check
    cases done
    exact (Flow.OrdinaryAccess.remove_iff _ _).mp step
  · intro ok
    exact ⟨true,t,(Flow.OrdinaryAccess.remove_iff _ _).mpr ok,require_iff.mpr ⟨rfl,.done⟩⟩

def installBindings : Code Unit :=
  reserve.bind fun _ =>
  (probe objectProto toStringKey (.object stringMethod)).bind fun _ =>
  erase.bind fun _ =>
    probe objectProto toStringKey .undef

theorem initialized : Runs machine installBindings boot () t ↔ Started t := by
  rw [installBindings,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,h,names,next⟩
    obtain ⟨⟨⟩,_,save,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨present,rfl⟩ := probe_iff.mp save
    obtain ⟨⟨⟩,_,write,last⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨now,rfl⟩ := probe_iff.mp last
    exact ⟨h,(Flow.Linear.Commands.trace reserved).mp (Flow.VM.execution_iff.mpr names),
      present,erase_iff.mp write,now⟩
  · rintro ⟨h,names,present,write,now⟩
    exact ⟨(),h,Flow.VM.execution_iff.mp ((Flow.Linear.Commands.trace reserved).mpr names),
      Flow.Runs.bind_iff.mpr ⟨(),h,probe_iff.mpr ⟨present,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(),t,erase_iff.mpr write,probe_iff.mpr ⟨now,rfl⟩⟩⟩⟩

def resolve : Code Unit :=
  (probe arrayProto toStringKey (.object method)).bind fun _ =>
  (probe method (key "call") (.object callFn)).bind fun _ =>
    probe objectProto toStringKey .undef

theorem resolved : Runs machine resolve h () t ↔
    Reads h arrayProto toStringKey (.object method) ∧
    Reads h method (key "call") (.object callFn) ∧
    Reads h objectProto toStringKey .undef ∧ h = t := by
  rw [resolve,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,other⟩
    obtain ⟨one,rfl⟩ := probe_iff.mp a
    obtain ⟨⟨⟩,_,b,c⟩ := Flow.Runs.bind_iff.mp other
    obtain ⟨two,rfl⟩ := probe_iff.mp b
    exact ⟨one,two,probe_iff.mp c⟩
  · rintro ⟨one,two,three,rfl⟩
    exact ⟨(),h,probe_iff.mpr ⟨one,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(),h,probe_iff.mpr ⟨two,rfl⟩,probe_iff.mpr ⟨three,rfl⟩⟩⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM
