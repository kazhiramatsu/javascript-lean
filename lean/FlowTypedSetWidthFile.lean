import FlowTypedSetBigIntFile
import Test262TypedSetWidth

/-! The explicitly named 64-bit constructor allocates the same layout
as the direct branch of the helper, without a factory sweep. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedSetWidthComposition
open TypedSetWidth
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (actual build build_iff)
open TypedSetBigIntComposition (setup Paths visit_iff)
variable {p : TypedSetWidth.Program}

def Checked (p : TypedSetWidth.Program) :=
  let request := TypedArraySetup.Request.direct p.2.count
  Trace (build request p.1 .passthrough) () (actual request p.1 .passthrough) () ∧
  request.layout p.1 .passthrough = TypedStaticStore.layout p.2.count p.1 .passthrough ∧
  Trace (setup p.2 .passthrough p.1) () () () ∧ Paths p.2 .passthrough p.1

theorem checked_iff : Checked p ↔ Passed p := by
  unfold Checked
  dsimp only
  rw [build_iff,and_iff_left rfl,visit_iff]
  exact Iff.rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetWidth.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetWidth.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetWidthComposition
