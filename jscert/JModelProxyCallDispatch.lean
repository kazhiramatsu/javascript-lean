import JModelProxyCallTrap

/-! Fixing a successful route uniquely fixes both the target of
dispatch and the post-lookup heap. Trap invocations expose the
actual freshly allocated array passed to the callback. -/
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
open Objects.Proxies.Forward (Endpoint Links)
open ProxyTransit (route enter Base Trap)
variable {n : Nat}

theorem dispatch {e : Endpoint} {links : Links S} {p : Base S A} {q : Trap S A}
    {out : Objects.Completion A}
    (path : Runs machine (route links sel n i) h (.normal e) u) :
    Runs machine (through links sel p q n i) h out t ↔ Runs machine (enter p q e) u out t := by
  rw [runs_iff,ProxyTransit.through,next,sequence,runs_iff.mp path,runs_iff]
  rfl

def Applied (m : Machine S) (body : Caller S) (f owner target : ObjectId)
    (self : V) (args : List V) (u : Heap S) (out : V) (t : Heap S) :=
  args.length ≤ Objects.Arrays.maxLength ∧ ∃ id a,
    listSite u m.arrayPrototype args = (id,a) ∧ Arguments u m.arrayPrototype args id a ∧
    Stage (body f (.object owner) [.object target,self,.object id]) a out t

def Built (m : Machine S) (body : Caller S) (f owner target : ObjectId)
    (nt : ObjectId) (args : List V) (u : Heap S) (j : ObjectId) (t : Heap S) :=
  args.length ≤ Objects.Arrays.maxLength ∧ ∃ id a,
    listSite u m.arrayPrototype args = (id,a) ∧ Arguments u m.arrayPrototype args id a ∧
    Stage (body f (.object owner) [.object target,.object id,.object nt]) a (.object j) t

theorem applied {v}
    (path : Runs machine (route m.links sel n i) h (.normal (.trap f owner target)) u) :
    Stage (call m sel body self args n i) h v t ↔ Applied m body f owner target self args u v t := by
  rw [stage,call,dispatch path,ProxyTransit.enter,onApply,produced,Applied]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => stage.symm

theorem built {j}
    (path : Runs machine (route m.links sel n i) h (.normal (.trap f owner target)) u) :
    Stage (construct m sel body args nt n i) h j t ↔ Built m body f owner target nt args u j t := by
  rw [stage,construct,dispatch path,ProxyTransit.enter,onNew,produced,Built]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => constructed.trans stage.symm

theorem forwarded_call {j out}
    (path : Runs machine (route m.links sel n i) h (.normal (.ordinary j)) u) :
    Runs machine (call m sel body self args n i) h out t ↔
      m.call u j self args = some (out,t) := by
  rw [call,dispatch path]
  exact handles m.call j self args

theorem forwarded_build {j out}
    (path : Runs machine (route m.links sel n i) h (.normal (.ordinary j)) u) :
    Runs machine (construct m sel body args nt n i) h out t ↔
      m.build u j args nt = some (out,t) := by
  rw [construct,dispatch path]
  exact atomic _

end JsProof.JSCert.Registered.ProxyCaller
