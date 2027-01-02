import FlowTypedRangeFillWrites

/-! Follow the actual factory chosen by each source row. The normal
conversion supplies the value, first element and clipped end consumed
by the write loop. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFillComposition
open TypedRangeFill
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
open TypedRangeComposition (member member_iff Linked Rows rows_iff normal normal_iff present present_iff)
open TypedSetGate (layout)
open TypedSetTables (view)
open TypedRange (filler start)
open ByteConversions (Column)
open TypedSetStore (Edits)
variable {p : TypedRangeFill.Program} {e : Element} {f : Factory} {r : Row} {k : Family}
  {i j n : Nat} {log : Objects.DataViews.History} {x : Datum} {w : Witness}
  {xs ys : Column} {es : Edits} {le : Bool}
open TypedSetTablesComposition (Created created_iff)

def Trial (k : Family) (e : Element) (f : Factory) (r : Row) :=
  let w := view r.how r.input e f
  Linked "fill" filler (layout r.input e (r.how.select f)) w.capacity ∧
  (∀ le, ∃ h, Created r.how r.input e f le h) ∧
  ∃ x a b t, Trace (normal k w.length r.request) start (.normal (.fill x a b)) t ∧
    Proven w r.input r.expected x a b

theorem visit_iff : (Trace (member "fill" filler e) () () () ∧ Trial k e f r) ↔ Visit r k e f := by
  constructor
  · rintro ⟨_,link,built,x,a,b,t,ran,answer⟩
    refine ⟨TypedRangeComposition.linked_iff.mp link,?_,x,a,b,t,normal_iff.mp ran,answer_iff.mp answer⟩
    intro le
    obtain ⟨h,init⟩ := built le
    exact ⟨h,created_iff.mp init⟩
  · rintro ⟨link,built,x,a,b,t,ran,answer⟩
    obtain ⟨got,access⟩ := member_iff.mpr link
    refine ⟨got,access,?_,x,a,b,t,normal_iff.mpr ran,answer_iff.mpr answer⟩
    intro le
    obtain ⟨h,init⟩ := built le
    exact ⟨h,created_iff.mpr init⟩

def Checked (p : TypedRangeFill.Program) :=
  Trace (present p.rows) () () () ∧ Rows p.family p.rows
    (fun e _ _ => member "fill" filler e) (Trial p.family)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,present_iff,rows_iff (goal:=fun e f r => Visit r p.family e f)
    (fun _ _ _ => visit_iff)]
  exact ⟨fun ⟨live,visits⟩ => ⟨live,visits⟩,fun ok => ⟨ok.nonempty,ok.rows⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRangeFill.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRangeFill.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRangeFillComposition
