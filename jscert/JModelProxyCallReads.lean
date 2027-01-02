import JModelProxyPlain
import JModelProxyStationary
import JModelProxyCallDispatch

/-! These clients read the call method and argument entries through
forwarding-only proxies. The result can forget the read heap because
the VM always returns the original heap here. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCaller
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward (Machine Arguments listSite arguments)
open Objects.BoundForward (Call Build)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller through through_iff Traps)
open ProxyCommit (Stage stage EndpointAt)
variable {S A : Type} {h u t : Heap S} {i f owner target nt : ObjectId}
  {args : List V} {self : V} {m : Machine S} {sel : Select S}
variable {body : Caller S}
open Test262.ProxyForward (getThrough readThrough inert)
open ProxyTransit (readPlain successes)

def get (i : ObjectId) (k : Key) : Flow.Linear.Code (Heap S) V :=
  successes (readPlain k (.object i) inert i)

theorem preserved {k : Key} {v : V}
    (done : Runs machine (get i k) h v t) : t = h := by
  have read := ProxyTransit.succeeded.mp done
  refine ProxyTransit.through_fixed (ProxyTransit.named_fixed _)
    (ProxyTransit.get_fixed (fun _ _ _ _ => rfl) k _) ?_ _ _ _ read
  intro f owner target a b c no
  cases no

theorem get_eq (i k) (h : Heap S) :
    effect (get i k) h = (getThrough h i k).map (fun v => (v,h)) := by
  rw [get,successes,sequence,effect_of_implements (ProxyTransit.read_plain k (.object i) inert i)]
  unfold getThrough
  cases e : readThrough k (.object i) inert h i with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c with
    | normal v =>
      have hit := (ProxyTransit.read_plain k (.object i) inert i).mpr e
      have same := preserved (i:=i) (k:=k) (ProxyTransit.succeeded.mpr hit)
      cases same
      rfl
    | _ => rfl

theorem get_iff {k v} :
    Runs machine (get i k) h v t ↔ getThrough h i k = some v ∧ h = t := by
  rw [runs_iff,get_eq]
  cases getThrough h i k with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some v => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

end JsProof.JSCert.Registered.ProxyCaller
