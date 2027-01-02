import FlowTypedInputHooksRoute
import FlowTypedArrayVisitsChecks

/-! The typed sample is allocated during each factory callback,
including helper failures. The table retains every pair of arguments
in helper order, even when the same array input is reused. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooksComposition
open TypedInputHooks
open TypedInputCells (Memory Event ops raised)
open TypedInputCellsComposition (assign assign_iff port models Image image_iff raised_iff)
open TypedStaticGate.Id (src arrayProto record)
open TypedInput (request)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.Assign (lengthKey indexKey)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
open TypedCtorNewComposition (nested nested_iff)
variable {p : TypedInputHooks.Program} {e : Element} {h t : Memory} {s : Shape}
  {out : End TypedInputCells.State} {f : Factory} {cb : Objects.Calls TypedInputCells.State}
open TypedArrayVisits (Across across_iff)
variable {half : Bool} {fs : List Factory}

theorem helpers_iff : Helpers p half fs ↔
    ∀ f ∈ fs, Visits (fun e => TypedInputHooks.Attempt p e f (route f).2)
      (p.family.elements half) := by
  induction fs with
  | nil => exact ⟨fun _ _ no => (nomatch no),fun _ => .nil⟩
  | cons f fs ih =>
    constructor
    · intro all
      cases all with
      | cons first rest =>
        intro g inside
        cases inside with
        | head => exact first
        | tail _ mem => exact ih.mp rest g mem
    · intro all
      exact .cons (all f (.head _)) (ih.mpr fun g mem => all g (.tail _ mem))

def Checked (p : TypedInputHooks.Program) :=
  ∀ (flags : Features) half, Across (fun f e => Routed p e f (route f).2)
    (fun (_ : Unit) _ _ => nested .int8 1) (p.family.elements half) flags.factories

theorem checked_iff : Checked p ↔ Passed p := by
  unfold Checked Passed
  refine forall_congr' fun flags => forall_congr' fun half => ?_
  rw [helpers_iff]
  apply across_iff
  intro f e
  constructor
  · exact fun ⟨ok,_⟩ => routed_iff.mp ok
  · intro ok
    have side := routed_iff.mpr ok
    refine ⟨side,fun _ => ?_⟩
    obtain ⟨s,h,out,_,_,body⟩ := side
    exact body.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInputHooks.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInputHooks.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInputHooksComposition
