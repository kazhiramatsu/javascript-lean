import FlowTypedDefineLoop

/-! Original ordinary, closed and numeric-looking descriptor tests.
Retain the environment and fixed-view restrictions even for arbitrary
syntax accepted by the relevant reader. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}
open TypedTransferPlans (Direct direct_iff)
open TypedRangeComposition (sequence_iff)
variable {area : Area}

def Checked (area : Area) (p : TypedDefine.Program) :=
  area.accepts p.style = true ∧
    ∀ flags : Features, TypedWindow.Environment flags → ∀ half,
      Direct (fun f e => schedule p e f) (fun f e => Side p e f)
        (p.family.elements half) (selected p.style flags)

theorem checked_iff : Checked area p ↔ Passed area p :=
  and_congr Iff.rfl <| forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    (direct_iff (ok:=fun f e => Body p e f) (fun _ _ => body_iff)).trans sequence_iff.symm

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedDefine.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedDefine.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedDefineComposition
