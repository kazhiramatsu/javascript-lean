import FlowTypedChangeLookup
import FlowTypedChangeMethod
import FlowTypedTransferDirect

/-! Run every listed row at the directly constructed receiver. The
outer helper repeats the same rows for each factory it visits, even
though the source does not use that factory inside the loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeComposition
open TypedChange
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open TypedArrayStates (Layout target)
open Objects.TypedArrays (Element Witness)
open ByteConversions (Column)
open Values (Datum)
open Flow.Linear (Code effect ask ask_iff)
open DataViewFlow (Trace)
variable {r : TypedChange.Row} {op : TypedChange.Action} {a : Snapshot}
  {n i : Nat} {l : Layout} {w : Witness} {e : Element} {f : Factory} {le : Bool}
  {xs ys : Column} {h t : Objects.DataViews.History}
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (Input made_iff each_iff)
open TypedTransferPlans (Direct direct_iff)
variable {p : TypedChange.Program}

def Run (r : TypedChange.Row) (le : Bool) (f : Factory) (e : Element) :=
  let s := r.origin.source.sample e
  Opened r.op (s.request.layout e f) (s.request.capacity e) ∧
  ∃ mem, Input r.origin.source e f le mem ∧
    TypedStorage.Image (s.snapshot e f le mem) r.origin.cells ∧
    Finished r (s.snapshot e f le mem)

def Evaluated (r : TypedChange.Row) (le : Bool) (f : Factory) (e : Element) :=
  Trace (acquire e r.origin.source) () () () ∧ Run r le f e

theorem evaluated_iff : Evaluated r le f e ↔ Invoked r e f le := by
  constructor
  · rintro ⟨acquired,linked,mem,ready,img,out⟩
    exact ⟨opened_iff.mp linked,mem,made_iff.mp ⟨acquired,ready⟩,
      TypedStorage.image_iff.mp img,finished_iff.mp out⟩
  · rintro ⟨linked,mem,made,img,out⟩
    obtain ⟨acquired,ready⟩ := made_iff.mpr made
    exact ⟨acquired,opened_iff.mpr linked,mem,ready,
      TypedStorage.image_iff.mpr img,finished_iff.mpr out⟩

def rows (p : TypedChange.Program) (_ : Factory) (e : Element) :=
  Flow.Series.compile (fun r : TypedChange.Row => acquire e r.origin.source) p.rows

def Details (p : TypedChange.Program) (le : Bool) (_ : Factory) (e : Element) :=
  ∀ r ∈ p.rows, Run r le .passthrough e

theorem rows_iff : (Trace (rows p f e) () () () ∧ Details p le f e) ↔
    TypedSpan.Every (fun r => Invoked r e .passthrough le) p.rows := by
  rw [rows,TypedArrayVisits.each,each_iff]
  constructor
  · exact fun ⟨head,tail⟩ r hit => evaluated_iff.mp ⟨head r hit,tail r hit⟩
  · exact fun all => ⟨fun r hit => (evaluated_iff.mpr (all r hit)).1,
      fun r hit => (evaluated_iff.mpr (all r hit)).2⟩

def Checked (p : TypedChange.Program) :=
  p.rows.isEmpty = false ∧ ∀ (flags : Features) half le,
    Direct (rows p) (Details p le) (Family.numeric.elements half) flags.factories

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨nonempty,all⟩
    refine ⟨nonempty,?_⟩
    intro flags half le
    rw [each_iff]
    exact (direct_iff (fun f _ => rows_iff (f:=f))).mp (all flags half le)
  · rintro ⟨nonempty,all⟩
    refine ⟨nonempty,?_⟩
    intro flags half le
    exact (direct_iff (ok:=fun _ e => TypedSpan.Every (fun r => Invoked r e .passthrough le) p.rows)
      (fun f _ => rows_iff (f:=f))).mpr (each_iff.mp (all flags half le))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedChange.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedChange.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedChangeComposition
