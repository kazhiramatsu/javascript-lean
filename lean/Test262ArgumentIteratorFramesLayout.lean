import Test262ArgumentIteratorFramesEnter
import Test262Methods

/-! The Array prototype iterator is the original values function. Supply its name from the standard intrinsic table, not from a test expression. Symbol zero denotes the well-known iterator in the argument frame. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def symbol : Key := .symbol 0

def site : Test262.Properties.Site := ⟨⟨["Array","prototype"],"values","values",0⟩,.name⟩

def queryName : Test262.Properties.Statement :=
  ⟨["Array","prototype","values"],"name",none,false,false,true⟩

theorem name_origin :
    Test262.Properties.lookup (Test262.Properties.standard "Array") queryName = some site := by rfl'

theorem named (i : ObjectId) :
    site.descriptor i = .data (FunctionSurface.str "values") false false true := rfl

def identity (m : Frame) := m.heap.extra.arrayValues

def decorate (m : Frame) : Option Frame := do
  let i ← identity m
  let o ← m.heap.node i
  return {m with heap := m.heap.setNode i (o.put (key "name") (site.descriptor i))}

def init (q : Actuals) : Option Frame := do decorate (← activate q)

theorem initialized {q m} (ok : init q = some m) :
    ∃ s i o, Activated q s ∧ identity s = some i ∧ s.heap.node i = some o ∧
      m.heap = s.heap.setNode i (o.put (key "name") (site.descriptor i)) ∧ m.id = s.id ∧
      m.links = (if q.unpack then [] else [⟨"a",0⟩,⟨"b",1⟩,⟨"c",2⟩]) := by
  unfold init at ok
  obtain ⟨s,a,r⟩ := unpack ok
  unfold decorate at r
  obtain ⟨i,b,r⟩ := unpack r
  obtain ⟨o,c,r⟩ := unpack r
  cases r
  exact ⟨s,i,o,activated a,b,c,rfl,rfl,links (m:=s) (activated a)⟩

end JsProof.Test262.ArgumentIteratorFrames
