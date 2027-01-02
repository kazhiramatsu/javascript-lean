import FlowTypedWithSite
import FlowTypedTransferDirect

/-! Run each source call in the same heap for both script modes and
for every selected constructor, backing factory and byte order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithComposition
open TypedWith
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open ByteConversions (Column)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.Linear (Code effect ask ask_iff)
open Flow (Runs)
variable {a : Snapshot} {w : Witness} {i k n : Nat} {le : Bool} {v x y : Datum} {ys : Column}
  {s t : Objects.DataViews.History}
open TypedTransferPlans (Direct direct_iff)
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (each_iff)
open GeneratorMeta (str)
variable {area : TypedWith.Area} {p : TypedWith.Program}

def Checked (area : TypedWith.Area) (p : TypedWith.Program) :=
  p.area = area ∧ p.calls ≠ [] ∧
  (p.mode = .order → log (advance p.mode TypedWith.start) = [str "index",str "value"]) ∧
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (fun _ e => acquire e p.source.source) (Run p le)
      (Family.numeric.elements half) flags.factories

theorem checked_iff : Checked area p ↔ Passed area p := by
  constructor
  · rintro ⟨which,nonempty,order,all⟩
    refine ⟨which,nonempty,order,?_⟩
    intro flags guard half le
    rw [each_iff]
    exact (direct_iff (fun _ _ => run_iff)).mp (all flags guard half le)
  · intro old
    refine ⟨old.profile,old.nonempty,old.logging,?_⟩
    intro flags guard half le
    exact (direct_iff (ok:=fun f e => Invoked p e f le)
      (fun _ _ => run_iff)).mpr (each_iff.mp (old.all flags guard half le))

def Pass (area : TypedWith.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedWith.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedWith.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWithComposition
