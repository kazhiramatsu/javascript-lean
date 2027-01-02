import JModelProxyMutationValidate

/-! Normal endpoint facts expose the precise argument vector,
target and heap of each callback invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
open Objects.Integrity.Proxy (honorsDefine)
variable {r target owner fn : ObjectId} {b : Bool}

theorem reported {d : Option Descriptor} :
    Stage (report api k fn owner target) h d t ↔
      api.links h target = .ordinary ∧
      api.report h fn owner target k = some (.normal d,t) ∧
      Checked target (fun o => honorsOwn o k d) t := by
  rw [report,callback]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,u,done,last⟩
    obtain ⟨rfl,rfl,ok⟩ := checked_iff.mp last
    exact ⟨done,ok⟩
  · rintro ⟨done,ok⟩
    exact ⟨_,_,done,checked_iff.mpr ⟨rfl,rfl,ok⟩⟩

theorem edited :
    Stage (edit api k fields fn owner target) h b t ↔
      api.links h target = .ordinary ∧
      api.edit h fn owner target k fields = some (.normal b,t) ∧
      (b = true → Checked target (fun o => honorsDefine o k fields) t) := by
  rw [edit,callback]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,u,done,last⟩
    obtain ⟨rfl,rfl,ok⟩ := validated.mp last
    exact ⟨done,ok⟩
  · rintro ⟨done,ok⟩
    exact ⟨_,_,done,validated.mpr ⟨rfl,rfl,ok⟩⟩

theorem fired :
    Stage (written api r k v fn owner target) h b t ↔
      api.links h target = .ordinary ∧
      (∃ a, api.call h fn (.object owner) [.object target,keyValue k,v,.object r] =
        some (.normal a,t) ∧ truthy a = b) ∧
      (b = true → Checked target (fun o => honorsWrite v (o.own k)) t) :=
  counted (p:=fun h => api.call h fn (.object owner)
    [.object target,keyValue k,v,.object r]) (flag:=truthy)

theorem deleted :
    Stage (erased api k fn owner target) h b t ↔
      api.links h target = .ordinary ∧
      (∃ a, api.call h fn (.object owner) [.object target,keyValue k] =
        some (.normal a,t) ∧ truthy a = b) ∧
      (b = true → Checked target (fun o => honorsOwn o k none) t) :=
  counted (p:=fun h => api.call h fn (.object owner)
    [.object target,keyValue k]) (flag:=truthy)

end JsProof.JSCert.Registered.ProxyCommit
