import FlowTypedCallbackGateEntry
import FlowIndependent
import FlowTypedCallbackInit

/-! Record a separate validation trace for each assertion. Recover the
inherited method and the non-callable argument from the completed batch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackGateComposition
open TypedCallbackGate
open TypedArrayStates (Layout target targetId)
open Objects.TypedArrays (Element Capacity)
open TypedArrayFamily (Features Factory Visits visits_iff)
open Flow.Linear (Code effect expansion)
open Flow.VM (start)
variable {l : Layout} {cap : Capacity} {arg : Candidate} {decision : Decision}
variable {p : TypedCallbackGate.Program} {f : Factory} {le : Bool} {k : Element}

def Verified (p : TypedCallbackGate.Program) (f : Factory) (le : Bool) (k : Element) :=
  let l := p.sample.request.layout k f
  let cap := Capacity.live (p.sample.request.capacity k)
  ∃ bytes, TypedFill.Initialized p.sample k f le bytes ∧
    Flow.Independent.Trace expansion []
      (fun a : Expectation => program l cap a.callback)
      (fun a d t => d = .callbackError p.source.length ∧ t = log l cap a.callback d [])
      p.assertions

theorem verified_iff : Verified p f le k ↔ TypedCallbackGate.Verified p f le k := by
  constructor
  · rintro ⟨bytes,init,ran⟩
    have ready := TypedFill.initialized_iff.mp init
    refine ⟨bytes,ready,?_⟩
    intro a seen
    obtain ⟨_,_,trace,rfl,rfl⟩ := Flow.Independent.trace_iff.mp ran a seen
    exact ⟨TypedCallback.lookup _ _,
      (rejects_iff ready.allocated.validated ready.length).mp trace,trace_iff.mp trace⟩
  · rintro ⟨bytes,ready,calls⟩
    refine ⟨bytes,TypedFill.initialized_iff.mpr ready,Flow.Independent.trace_iff.mpr fun a seen => ?_⟩
    exact ⟨_,_,trace_iff.mpr (calls a seen).2.2,rfl,rfl⟩

def Passed (p : TypedCallbackGate.Program) :=
  p.assertions ≠ [] ∧ ∀ flags : Features, flags.immutable = false →
    ∀ half little, ∀ f ∈ flags.factories, Visits (Verified p f little) (p.family.elements half)

theorem passed_iff : Passed p ↔ TypedCallbackGate.Passed p := by
  constructor
  · rintro ⟨live,visits⟩
    exact ⟨live,fun flags off half little f selected => visits_iff.mpr fun k member =>
      verified_iff.mp (visits_iff.mp (visits flags off half little f selected) k member)⟩
  · exact fun h => ⟨h.nonempty,fun flags off half little f selected => visits_iff.mpr fun k member =>
      verified_iff.mpr (visits_iff.mp (h.constructors flags off half little f selected) k member)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackGate.Tokens}
    {p : TypedCallbackGate.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackGate.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackGateComposition
