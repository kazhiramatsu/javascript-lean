import Test262FunctionComputedNameTrace

/-! Each Get leading to the function identity is followed by a separate Get of name. Inherited instance methods use the original instance as receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (Via)
open FunctionSurface (call)
open Test262.Properties (same same_iff)

def query (s : Scene) (q : Query) : Option Unit := do
  let id ← resolve s q.owner
  guard q.label.accept
  let found ← FunctionMetadata.titleAt s.heap id (.string q.label.units) q.channel
  guard (same found (.primitive (.text q.expected)))

def Matched (s : Scene) (q : Query) :=
  ∃ id i, Address s q.owner id ∧ q.label.Resolves q.label.units ∧
    Via s.heap id (.string q.label.units) q.channel (.object i) ∧
    Get call s.heap i infoName (.object i) 4 (.normal (.primitive (.text q.expected)),s.heap)

theorem matched {s q u} (ok : query s q = some u) : Matched s q := by
  obtain ⟨id,hit,n⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,eligible,n⟩ := Assign.bind_some_iff.mp n
  obtain ⟨v,name,validated⟩ := Assign.bind_some_iff.mp n
  rw [(same_iff _ _).mp (guarded validated)] at name
  obtain ⟨i,member,read⟩ := FunctionMetadata.reads_title name
  exact ⟨id,i,address hit,resolved (guarded eligible),member,read⟩

end JsProof.Test262.FunctionComputedName
