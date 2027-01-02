import JModelProxyMutationDescribe

/-! Delete and set have different argument lists and validate
different invariants, even on the same key. A falsy response
propagates the updated state without inspecting the target again. -/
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
open Objects.Proxies.Forward.Mutations (removeTrap writeTrap)
open Objects.Proxies.Removal (finish)

def erased (api : API S) (k : Key) : Trap S Bool :=
  fun f owner target => ordinary api target <|
    next (lift (fun h => api.call h f (.object owner) [.object target,keyValue k]))
      (fun x => validate target (fun o => honorsOwn o k none) (truthy x))

def written (api : API S) (r : ObjectId) (k : Key) (v : V) : Trap S Bool :=
  fun f owner target => ordinary api target <|
    next (lift (fun h => api.call h f (.object owner) [.object target,keyValue k,v,.object r]))
      (fun x => validate target (fun o => honorsWrite v (o.own k)) (truthy x))

theorem erased_iff (api : API S) (k) :
    Traps (erased api k) (removeTrap api k) := by
  intro f owner target h out t
  dsimp only [erased,removeTrap]
  rw [ordinary,Runs.read_iff]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact chain (g:=finish target k)
      (atomic (fun h => api.call h f (.object owner) [.object target,keyValue k]))
      (fun v => validate_iff target (fun o => honorsOwn o k none) (truthy v))
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Implements.blocked _

theorem written_iff (api : API S) (r k v) :
    Traps (written api r k v) (writeTrap api r k v) := by
  intro f owner target h out t
  dsimp only [written,writeTrap]
  rw [ordinary,Runs.read_iff,guard]
  by_cases eq : api.links h target = .ordinary
  · rw [ite_eq_left eq,ite_eq_left eq]
    rw [chain (atomic (fun h => api.call h f (.object owner) [.object target,keyValue k,v,.object r]))
      (k:=fun x => validate target (fun o => honorsWrite v (o.own k)) (truthy x))
      (fun x => validate_iff target (fun o => honorsWrite v (o.own k)) (truthy x))]
    dsimp only [bind,Option.bind,pure]
    cases api.call h f (.object owner) [.object target,keyValue k,v,.object r] with
    | none => rfl
    | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact Implements.blocked _

def remove (api : API S) (m : Methods S) (n : Nat) (k : Key) : Base S Bool :=
  through api.links m.erase (fun i => lift (fun h => Objects.Deletion.remove h i k))
    (erased api k) n

theorem remove_iff (ok : Models m api) (n k i) :
    Implements machine (remove api m n k i)
      (fun h => Objects.Proxies.Forward.Mutations.remove api n k h i) :=
  through_iff (plain := fun h j => Objects.Deletion.remove h j k)
    ok.erase (fun _ => atomic _) (erased_iff api k) _ _ _

end JsProof.JSCert.Registered.ProxyCommit
