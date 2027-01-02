import FlowTypedRangeCopy

/-! Bind every replayed row to the source and the corresponding
helper roster. Empty source tables do not discharge the judgment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeComposition
open TypedRange
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedRange.Program}

def present {A : Type} (xs : List A) := expect (xs.isEmpty = false)

theorem present_iff {A : Type} {xs : List A} :
    Trace (present xs) () () () ↔ xs ≠ [] := by
  rw [present,expect_iff]
  cases xs with
  | nil => exact ⟨fun h => (nomatch h),fun no => False.elim (no rfl)⟩
  | cons => exact ⟨fun _ no => (nomatch no),fun _ => rfl⟩

def Checked (p : TypedRange.Program) :=
  Trace (present p.rows) () () () ∧
    Rows p.family p.rows (fun e _ _ => member "copyWithin" method e) (Trial p.family)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,present_iff,rows_iff (goal := fun e f r => Successful r p.family e f)
    (fun _ _ _ => trial_iff)]
  exact ⟨fun ⟨live,visits⟩ => ⟨live,visits⟩,fun ok => ⟨ok.nonempty,ok.rows⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRange.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRange.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRangeComposition
