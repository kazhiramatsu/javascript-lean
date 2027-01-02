import FlowTypedChangeKindIntrinsic
import FlowTypedChangeFile

/-! The three observations each start from a separately acquired view.
The constructor edit, method body and result share its kind and size. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKindComposition
open TypedChangeKind
open TypedArrayFamily (Family Factory Features address)
open TypedSpecies (State Memory symbol customId resultId call)
open Objects.SpeciesConstructor (ctorKey)
open Objects.TypedArrays (Element)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {o : Override} {e : Element} {f : Factory} {le : Bool}
  {h : Memory} {n : Nat} {r : TypedChange.Row}
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (each_iff)
open TypedTransferPlans (Direct direct_iff)
open TypedChangeComposition (Run evaluated_iff)
variable {p : TypedChangeKind.Program}

def rows (r : TypedChange.Row) (_ : Factory) (e : Element) :=
  Flow.Series.compile (fun _ => acquire e r.origin.source) order

def Details (r : TypedChange.Row) (le : Bool) (f : Factory) (e : Element) :=
  ∀ o ∈ order, Configured o ∧ Run r le f e ∧ Prototype e o.after r.origin.cells.length

theorem rows_iff : (Trace (rows r f e) () () () ∧ Details r le f e) ↔
    TypedSpan.Every (Call r e f le) order := by
  rw [rows,TypedArrayVisits.each,each_iff]
  constructor
  · rintro ⟨get,all⟩ o hit
    obtain ⟨setup,body,obs⟩ := all o hit
    exact ⟨configured_iff.mp setup,evaluated_iff.mp ⟨get o hit,body⟩,prototype_iff.mp obs⟩
  · intro all
    refine ⟨fun o hit => (evaluated_iff.mpr (all o hit).body).1,?_⟩
    intro o hit
    have ok := all o hit
    exact ⟨configured_iff.mpr ok.edited,(evaluated_iff.mpr ok.body).2,prototype_iff.mpr ok.answered⟩

def Checked (p : TypedChangeKind.Program) :=
  (∀ e, different e ≠ e ∧ TypedSameType.intrinsic (different e) ≠ TypedSameType.intrinsic e) ∧
  ∀ flags : Features, flags.immutable = false → ∀ half le,
    Direct (rows p.row) (Details p.row le) (Family.numeric.elements half) flags.factories

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨changes,all⟩
    refine ⟨changes,?_⟩
    intro flags valid half le
    rw [each_iff]
    exact (direct_iff (fun f _ => rows_iff (f:=f))).mp (all flags valid half le)
  · intro old
    refine ⟨old.switches,?_⟩
    intro flags valid half le
    exact (direct_iff (ok:=fun f e => TypedSpan.Every (Call p.row e f le) order)
      (fun f _ => rows_iff (f:=f))).mpr (each_iff.mp (old.visits flags valid half le))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedChangeKind.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedChangeKind.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedChangeKindComposition
