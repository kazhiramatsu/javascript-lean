import JModelProxyStationary

/-! A proxy trap may in general mutate the heap. If successful lookups
and successful callbacks preserve it, the same holds for both queries. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransit
open Objects (Heap ObjectId Outcome Key Descriptor)
open Objects.Proxies (Direct Trapped)
open Objects.Proxies.Forward (Endpoint Links Lookup Enabled Reaches Dispatched)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
variable {S A B : Type} {h u t : Heap S} {i : ObjectId} {fuel : Nat}
variable {links : Links S} {lookup : Lookup S} {m : Select S}
open Objects.Proxies.Forward (Queries)

theorem checked_fixed (id : ObjectId) (test : Objects.Object → A → Bool) (a : A) :
    Fixed (S:=S) (Flow.ProxyEffect.check id test a) := by
  intro h b t run
  rw [Flow.ProxyEffect.check,Runs.read_iff] at run
  cases eq : h.node id <;> rw [eq] at run
  · cases run
  · rename_i o
    dsimp only at run
    cases yes : test o a <;> rw [yes] at run <;> cases run
    rfl

theorem access_fixed (id : ObjectId) (k : Key) :
    Fixed (S:=S) (Flow.ProxyPresence.ordinary id k) := by
  intro h b t run
  have hit := (Flow.ProxyPresence.ordinary_iff id k).mp run
  dsimp only [Objects.Proxies.Presence.direct] at hit
  cases eq : Objects.search h id k h.nodes.length <;> rw [eq] at hit <;> cases hit
  rfl

theorem read_fixed {q : Queries S} {fn : Caller S}
    (stable : ∀ i, Fixed (m i)) (inert : Inert q.accessors)
    (callback : ∀ f self args, Fixed (fn f self args)) (k r n i) :
    Fixed (read q m fn k r n i) := by
  apply through_fixed stable (get_fixed inert k r)
  intro f owner target h a t run
  rw [onGet,Runs.read_iff] at run
  by_cases eq : q.links h target = .ordinary
  · rw [ite_eq_left eq] at run
    exact Fixed.next (callback _ _ _) (checked_fixed target _) run
  · rw [ite_eq_right eq] at run
    cases run

theorem has_fixed {q : Queries S} {fn : Caller S}
    (stable : ∀ i, Fixed (m i))
    (callback : ∀ f self args, Fixed (fn f self args)) (k n i) :
    Fixed (has q m fn k n i) := by
  apply through_fixed stable (fun j => access_fixed j _)
  intro f owner target h a t run
  rw [onHas,Runs.read_iff] at run
  by_cases eq : q.links h target = .ordinary
  · rw [ite_eq_left eq] at run
    refine Fixed.next (callback _ _ _) (q:=Flow.ProxyPresence.settle target k) ?_ run
    intro v
    rw [Flow.ProxyPresence.settle]
    cases Objects.Properties.truthy v
    · rw [ite_eq_right (by decide : false ≠ true)]
      exact checked_fixed _ _ _
    · intro h b t run
      cases run
      rfl
  · rw [ite_eq_right eq] at run
    cases run

end JsProof.JSCert.Registered.ProxyTransit
