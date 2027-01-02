import FlowTypedInternalAction
import FlowTypedCallbackInit
import FlowTypedArrayVisits

/-! Only the direct factory is admissible. This keeps harness copies
from triggering the getters outside the observed method. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternalComposition
open TypedInternal
open TypedSpecies (Input original)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features visits_iff)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open GeneratorMeta (key)
variable {p : TypedInternal.Program} {a : Input} {e : Element} {le : Bool}
  {mem : Bytes} {s : Snapshot} {i n : Nat}
open TypedArrayVisits (visit visit_iff)
open TypedFill (Initialized initialized_iff)
open TypedCtorNewComposition (expect expect_iff)

def Checked (p : TypedInternal.Program) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧
  Trace (expect (p.reads = 0)) () () () ∧
  ∀ half le, let es := p.input.family.elements half
    Trace (visit (method p.action) es) () es () ∧
    ∀ e ∈ es, Hooks e (key p.action.name) ∧ ∃ mem,
      Initialized p.input.sample e .passthrough le mem ∧ Body p.input e le mem p.action

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨direct,total,all⟩
    refine ⟨direct,expect_iff.mp total,fun half le => visits_iff.mpr ?_⟩
    intro e seen
    obtain ⟨methods,calls⟩ := all half le
    obtain ⟨hooks,mem,init,run⟩ := calls e seen
    exact ⟨hooks_iff.mp hooks,mem,initialized_iff.mp init,
      body_iff.mp ⟨(visit_iff.mp methods).2 e seen,run⟩⟩
  · intro ok
    refine ⟨ok.direct,expect_iff.mpr ok.calls,fun half le => ?_⟩
    have all := visits_iff.mp (ok.run half le)
    constructor
    · refine visit_iff.mpr ⟨rfl,?_⟩
      intro e seen
      obtain ⟨_,_,_,ran⟩ := all e seen
      exact (body_iff.mpr ran).1
    · intro e seen
      obtain ⟨hooks,mem,ready,ran⟩ := all e seen
      exact ⟨hooks_iff.mpr hooks,mem,initialized_iff.mpr ready,(body_iff.mpr ran).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInternal.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInternal.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInternalComposition
