import FlowDataViewRangeFile

/-!
A successful host-enabled file crosses a real cut. Its prefix and
suffix concatenate without a synthetic assertion result. The detached
buffer ID is resolved at the cut itself, retaining every alias.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDetachComposition
open Objects Objects.DataViews DataViewRange
open DataViewRangeComposition (File program cut)
open DataViewFlow (Trace)
variable {t : State} {p : DataViewRange.Program} {es : List Event} {strict : Bool}


theorem occurrence {s : Statement} (present : s ∈ p) :
    ∃ xs ys, p = xs ++ s::ys := by
  induction present with
  | @head l => exact ⟨[],l,rfl⟩
  | tail a _ ih =>
    obtain ⟨xs,ys,rfl⟩ := ih
    exact ⟨a::xs,ys,rfl⟩

theorem required (ok : File true p es t) :
    ∃ xs ref ys first before obj after last, p = xs ++ .detach ref :: ys ∧
      Trace (program xs) {} first before ∧ Trace (cut ref) before obj after ∧
      DataViewDetach.Detached before after ref obj ∧
      Trace (program ys) after last t ∧ es = first ++ last := by
  obtain ⟨ref,seen⟩ := (DataViewRangeComposition.file_iff.mp ok).required
  obtain ⟨xs,ys,rfl⟩ := occurrence seen
  obtain ⟨first,before,obj,after,last,proof⟩ := DataViewRangeComposition.at_cut ok.execution
  exact ⟨xs,ref,ys,first,before,obj,after,last,rfl,proof⟩

def Pass := DataViewRangeComposition.PassWith true

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewDetach.Pass strict effective :=
  DataViewRangeComposition.pass_with_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewRange.Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : DataViewDetach.check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,
    DataViewRangeComposition.file_iff.mpr done⟩

end JsProof.Test262.DataViewDetachComposition
