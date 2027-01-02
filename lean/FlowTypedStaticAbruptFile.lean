import FlowTypedStaticAbruptVerify

/-! A second unmapped call sees the last marker left by the mapped
call. Each invocation independently validates its typed destination. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbruptComposition
open TypedStaticAbrupt
open TypedStaticValues (State Memory)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open TypedSequencePlans (Transfer transferred_iff)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedStaticAbrupt.Program} {e : Element} {z : End State}
  {mapped : Bool} {h t : Memory} {v m : V}
open TypedArrayFamily (Visits visits_iff)
open TypedArrayVisits (visit visit_iff)

def Replays (p : TypedStaticAbrupt.Program) (e : Element) :=
  (∃ z, Trial p p.action.needsMap p.action.starts z e) ∧
  (p.action.needsMap = true → ∃ z, Trial p false p.action.expect z e)

theorem replays_iff : Replays p e ↔ Repeated p e := by
  constructor
  · rintro ⟨⟨z,first⟩,again⟩
    refine ⟨⟨z,trial_iff.mp first⟩,fun yes => ?_⟩
    obtain ⟨u,next⟩ := again yes
    exact ⟨u,trial_iff.mp next⟩
  · intro ok
    obtain ⟨z,first⟩ := ok.first
    refine ⟨⟨z,trial_iff.mpr first⟩,fun yes => ?_⟩
    obtain ⟨u,next⟩ := ok.next yes
    exact ⟨u,trial_iff.mpr next⟩

def permits (p : TypedStaticAbrupt.Program) (e : Element) :=
  expect (TypedArrayWrite.isBig e = p.batch.g.big)

def Checked (p : TypedStaticAbrupt.Program) :=
  ∀ half,
    let kinds := p.family.elements half
    (Trace (visit (permits p) kinds) () kinds () ∧ ∀ e ∈ kinds, Replays p e)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · intro all half
    exact visits_iff.mpr fun e mem => replays_iff.mp ((all half).2 e mem)
  · intro all half
    have each := visits_iff.mp (all half)
    refine ⟨visit_iff.mpr ⟨rfl,?_⟩,fun e mem => replays_iff.mpr (each e mem)⟩
    intro e mem
    obtain ⟨_,first⟩ := (each e mem).first
    exact expect_iff.mpr first.support.2.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedStaticAbrupt.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedStaticAbrupt.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedStaticAbruptComposition
