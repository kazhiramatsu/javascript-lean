import JModelProxyQueryFixed

/-! Reify the bounded route, including a quantitative budget, separately
from the selected endpoint and its continuation. Both use the original
heap if normal lookup is known to preserve it. -/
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
open Flow.VM (Trace start)
open Flow.Linear (expansion)

def Visit (links : Links S) (lookup : Lookup S) (m : Select S)
    (p : Base S A) (q : Trap S A) (fuel i) (h : Heap S) (a : A) (t : Heap S) :=
  ∃ n ep, n ≤ fuel ∧ Reaches links lookup h i n (.normal ep,h) ∧
    Trace expansion (start (route links m fuel i) h) (start (.done (.normal ep)) h) ∧
    Trace expansion (start (enter p q ep) h) (start (.done (.normal a)) t)

theorem visits {p : Base S A} {q : Trap S A} {a : A}
    (ok : Selects m lookup) (same : ∀ j, Fixed (m j)) :
    Visit links lookup m p q fuel i h a t ↔
      Runs machine (through links m p q fuel i) h (.normal a) t := by
  rw [normal]
  constructor
  · rintro ⟨_,ep,_,_,head,last⟩
    exact ⟨ep,_,Flow.VM.execution_iff.mp head,Flow.VM.execution_iff.mp last⟩
  · rintro ⟨ep,u,run,invoke⟩
    cases route_fixed same links fuel i run
    obtain ⟨n,bound,seen⟩ := (arrives ok).mp run
    exact ⟨n,_,bound,seen,Flow.VM.execution_iff.mpr run,Flow.VM.execution_iff.mpr invoke⟩

end JsProof.JSCert.Registered.ProxyTransit
