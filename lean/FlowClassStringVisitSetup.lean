import FlowClassStringVisitFlags

/-! Build the base properties as literal definitions, publish the identity, then construct the optional child. Each step sees the heap and method table created by the preceding step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

def prepare (l : Layout) : Task ObjectId :=
  (initialObject l.flags).bind fun base =>
  (fields .literal base l.fields).bind fun _ =>
  (heap.embed (bindAs l.baseName base)).bind fun _ => inheritFrom base l.child

theorem prepare_iff {l i t} : Runs machine (prepare l) start i t ↔ Prepared l i t := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨base,_,init,tail⟩
    obtain ⟨u,alloc,rfl⟩ := initial_iff.mp init
    obtain ⟨_,x,wrote,rest⟩ := Runs.bind_iff.mp tail
    obtain ⟨_,_,saved,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,bound,rfl⟩ := heap.frame.mp saved
    rw [bindAs,Runs.read_iff,Runs.write_iff] at bound
    cases bound
    have fresh := (flags StringScripts.initial l.flags).allocate_fresh (proto 0)
    rw [alloc] at fresh
    exact ⟨_,base,u,x,rfl,alloc,fresh,fields_iff.mp wrote,inherit_iff.mp more⟩
  rintro ⟨_,base,u,x,rfl,alloc,_,wrote,more⟩
  exact ⟨base,_,initial_iff.mpr ⟨u,alloc,rfl⟩,.bind (fields_iff.mpr wrote)
    (.bind (heap.frame.mpr ⟨_,.read (.write .done),rfl⟩) (inherit_iff.mpr more))⟩

theorem setup_iff {l i t} : setup l = some (i,t) ↔ Prepared l i t := by
  refine ⟨prepared,?_⟩
  rintro ⟨_,base,u,x,rfl,alloc,_,wrote,more⟩
  cases alloc
  exact Assign.bind_some_iff.mpr ⟨x,install_iff.mpr wrote,extend_iff.mpr more⟩

end JsProof.Test262.StringVisit.VisitFlow
