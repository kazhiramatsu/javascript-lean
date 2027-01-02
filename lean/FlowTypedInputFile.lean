import FlowTypedInputCalls

/-! Apply the constructor history at each width. The generator branch
also carries the suspended continuation and its throw-on-resume proof. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputComposition
open TypedInput
open TypedStaticGate (State Event Memory iteratorKey errorObject)
open TypedStaticGate.Id (src)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
variable {p : TypedInput.Program} {s : Source} {e : Element} {h t : Memory}
  {out : End TypedStaticGate.State} {a : TypedInput.Attempt} {w : Write}
variable {xs : List TypedInput.Attempt}

theorem chain_iff : (∃ t, Chain s e xs h t) ↔ Executed s e h xs := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => .empty,fun _ => ⟨h,empty.mpr rfl⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨t,ran⟩
      obtain ⟨u,out,set,exec,tail⟩ := cons.mp ran
      exact .cons set exec (ih.mp ⟨t,tail⟩)
    · intro ran
      cases ran with
      | cons set exec suffix =>
        obtain ⟨t,more⟩ := ih.mpr suffix
        exact ⟨t,cons.mpr ⟨_,_,set,exec,more⟩⟩

def Checked (p : TypedInput.Program) :=
  p.calls ≠ [] ∧ (p.source = .iterator → Suspends) ∧
    ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
    ∀ half, Visits (fun e => ∃ t, Chain p.source e p.calls (initial p.source) t)
      (p.family.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨live,_,all⟩
    exact ⟨live,fun flags => ⟨(all flags).1,fun half => TypedArrayFamily.visits_iff.mpr
      fun e inside => chain_iff.mp (TypedArrayFamily.visits_iff.mp ((all flags).2 half) e inside)⟩⟩
  · rintro ⟨live,all⟩
    exact ⟨live,fun _ => suspends,fun flags => ⟨(all flags).1,fun half =>
      TypedArrayFamily.visits_iff.mpr fun e inside =>
        chain_iff.mpr (TypedArrayFamily.visits_iff.mp ((all flags).2 half) e inside)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInput.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInput.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInputComposition
