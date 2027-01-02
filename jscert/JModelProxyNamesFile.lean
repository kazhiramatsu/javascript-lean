import JModelProxyNamesObservation
import Test262ProxyNames

/-! One trace spans optional wrapper setup, dispatch, list creation,
enumeration where applicable, and every result-array observation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
open Test262.ProxyNames (Model Observation realm asArray api strings)
open Test262.ProxyForward (targetId handlerId trapId resultId inert links readThrough)
open Test262.ProxyUpdate (Memory)
open Test262.GeneratorMeta (num)
open ProxyCommit (Command expect)
variable {h u t : Heap Memory} {k : Key} {ks xs ys : List Key}
  {i j : ObjectId} {p : Script}
open Flow.VM (Trace start)
open Test262.ProxyNames (arrays Passed)

def Checked (helpers : Bool) (p : Script) :=
  arrays p = helpers ∧ ∃ h ks u t,
    Runs machine (setup p) (initialHeap p) () h ∧ Selected p h ks u ∧
    Runs machine (observe p ks) u () t ∧
    Trace Flow.Linear.expansion (Flow.VM.start (execute p) (initialHeap p)) (Flow.VM.start (.done ()) t)

theorem checked (helpers p) : Passed helpers p ↔ Checked helpers p := by
  constructor
  · rintro ⟨mode,h,ks,u,ready,seen,ok⟩
    obtain ⟨t,observe⟩ := observed.mpr ok
    have first := setup_iff.mpr ready
    have keys := selected.mpr seen
    exact ⟨mode,h,ks,u,t,first,keys,observe,
      Flow.VM.execution_iff.mpr (execution.mpr ⟨_,_,_,first,keys,observe⟩)⟩
  · rintro ⟨mode,h,ks,u,t,first,hit,last,_⟩
    exact ⟨mode,h,ks,u,setup_iff.mp first,selected.mp hit,observed.mp ⟨_,last⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict helpers : Bool} :
    Test262.ProxyNames.Pass helpers strict src ↔ Accepted sys first Test262.ProxyNames.lexAll
      Test262.ProxyNames.parse strict src (Checked helpers) :=
  Series.file (checked helpers)

end JsProof.JSCert.Registered.ProxyListing
