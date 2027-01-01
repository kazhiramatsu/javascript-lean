import FlowDataViewBytesHistory
import Test262DataViewShared

/-!
Each share creates a fresh, fixed-capacity block in a single agent.
The projection intentionally allows programs with reads only. It does
not admit publication, resizing or concurrent writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewSharedComposition
open Objects Objects.DataViews Flow.Linear DataViewShared
open DataViewFlow (Trace)
open DataViewBytes (Event World advance InBounds V)
open DataViewBytesComposition (At statement)
variable {h t u : World} {es pre post : List Event} {strict : Bool}
  {xs ys p : DataViewShared.Program} {a : Access} {w : Update} {v : V}
  {before after : World} {pick : Encoding} {bytes : Bytes}


def program (p : DataViewShared.Program) := DataViewBytesComposition.program (project p)

theorem script_iff :
    Trace (program p) h es t ↔ DataViewBytes.Runs h (project p) es t :=
  DataViewBytesComposition.script_iff

theorem append :
    Trace (program (xs ++ ys)) h es t ↔
      ∃ first mid last, Trace (program xs) h first mid ∧
        Trace (program ys) mid last t ∧ es = first ++ last := by
  rw [program,project,List.map_append]
  exact DataViewBytesComposition.append

theorem fresh {name : String} {n : Nat}
    (run : Trace (statement (Statement.share name n).project) h none t) :
    t.scope.heap.node h.scope.heap.next = some (.allocated (.buffer (.live n))) ∧
    (∀ id, id < h.scope.heap.next → t.scope.heap.node id = h.scope.heap.node id) ∧
    t.writes = h.writes ∧ t.methods = h.methods := by
  cases DataViewBytesComposition.statement_iff.mp run with
  | bind ok =>
    rw [DataViewRange.State.bind] at ok
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
    rw [(buffer_identity h.scope n).1] at rest
    cases rest
    exact ⟨(buffer_identity h.scope n).2.1,(buffer_identity h.scope n).2.2,rfl,rfl⟩

theorem sources (run : Trace (program p) h (pre ++ .read a v :: post) t) :
    ∃ before after, At (project p) h pre before (.read a v) after post t ∧
      before.writes = advance pre h.writes ∧ after.writes = before.writes ∧
      ∀ pick, Admits pick t.writes →
        (∃ bytes, Isolated.Coherent pick before.writes a.span bytes) ∧
        ∀ bytes, Isolated.Coherent pick before.writes a.span bytes →
          InBounds after.scope a ∧ a.op.write = false ∧ a.op.format.decode (a.span.read bytes) = v := by
  obtain ⟨before,after,loc⟩ := DataViewBytesComposition.at_iff.mp run
  obtain ⟨early,same,_⟩ := DataViewBytesComposition.position loc
  refine ⟨before,after,loc,early,same,fun pick allowed =>
    ⟨⟨_,Isolated.coherent_replay _ _ _⟩,?_⟩⟩
  intro bytes coherent
  obtain ⟨live,mode,_,decoded⟩ := DataViewBytesComposition.read_at loc allowed
  exact ⟨live,mode,coherent.word ▸ decoded⟩

end JsProof.Test262.DataViewSharedComposition
