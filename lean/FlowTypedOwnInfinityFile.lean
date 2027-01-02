import FlowTypedOwnInfinityCall
import FlowTypedOwnBounded

/-! This reader is sloppy only. No strict-mode script is introduced
for the with statement. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinityComposition
open TypedOwnInfinity
open Objects (Heap)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros)
open TypedInputCells (State)
open GeneratorMeta (V key num)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff executeAt executeAt_iff)
open TypedArrayFactoryComposition (followed)
variable {p : TypedOwnInfinity.Program} {e : Element} {v : Nat}

def Checked (p : TypedOwnInfinity.Program) :=
  TypedOwnComposition.Bounded p.family (callback p) (Side p)

theorem checked_iff : Checked p ↔ Passed p :=
  TypedOwnComposition.bounded_iff (goal:=Observed p) (fun _ => observed_iff)

def Pass (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll false effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {effective : String} : Pass effective ↔ TypedOwnInfinity.Pass effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) : Pass (script false src) :=
  pass_iff.mpr (TypedOwnInfinity.pass bind comment lex read checked)

end JsProof.Test262.TypedOwnInfinityComposition
