import FlowClassStringUnitLoop
import FlowClassStringUnitQuestion

/-! Source-level equivalence. Simple assertions preserve the caller's
    heap, and loops retain both columns up to their unique end index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

def Accepted : Program → Prop
  | .sequence qs => (!qs.isEmpty) = true ∧
      Flow.VM.Trace Flow.Linear.expansion
        (Flow.VM.start (Flow.Series.compile question qs) realm)
        (Flow.VM.start (.done ()) realm)
  | .loop p => Trace p p.xs.length p.heap

theorem accepted_iff {p} : Accepted p ↔ Proved p := by
  cases p with
  | sequence qs =>
    rw [Accepted,Proved,series_iff]
    exact ⟨fun ⟨on,all,_⟩ => ⟨on,all⟩,fun ⟨on,all⟩ => ⟨on,all,rfl⟩⟩
  | loop p =>
    rw [Accepted,Proved,loop_iff]
    exact ⟨fun ⟨ok,run,_⟩ => ⟨ok,run⟩,fun ⟨ok,run⟩ => ⟨ok,run,rfl⟩⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Accepted p

theorem pass_iff {strict src} : Pass strict src ↔ StringUnits.Pass strict src :=
  ⟨fun ⟨ts,p,l,r,v⟩ => ⟨ts,p,l,r,accepted_iff.mp v⟩,
   fun ⟨ts,p,l,r,v⟩ => ⟨ts,p,l,r,accepted_iff.mpr v⟩⟩

end JsProof.Test262.StringUnits.UnitFlow
