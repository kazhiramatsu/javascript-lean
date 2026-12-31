import Test262ArgumentIteratorFramesNext
import Test262ForOfValuesGenerator

/-! The only replacement accepted is a local function* whose entire body is a finite list of yields. The callable token must be freshly allocated and read back from the arguments object. The identity model does not expose its internal prototype or construction. -/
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

def generatorBody (xs : List Nat) := xs.map (fun n => (.num n : ForOf.Scalar))

def runGenerator (xs : List Nat) : Option (List V) := do
  let ys ← ForOf.Sequence.ordinary (generatorBody xs)
  return ys.map fun y => .primitive y.datum

open ForOf ForOf.Sequence in
def Exhausted (xs : List Nat) (vs : List V) :=
  let ys := generatorBody xs
  Execution (generator (observe id incremented)) [] (ys.length+1) .undef
    ⟨ready false ys,{}⟩ (finish id incremented {} .undef ys) ∧
    vs = ys.map fun y => .primitive y.datum

theorem exhausted {xs vs} (ok : runGenerator xs = some vs) : Exhausted xs vs := by
  rw [runGenerator,ForOf.Sequence.ordinary_exact] at ok
  cases ok
  exact ⟨ForOf.Sequence.visits ..,rfl⟩

def replace (m : Frame) : Option Frame := do
  let t ← change m .replace
  let fn := m.heap.nodes.length + 1
  guard (decide (target t = some (.object fn)))
  let .some .opaqueFunction := DescriptorScripts.functionAt t.heap fn | none
  return t

def Replaced (m t : Frame) :=
  let fn := m.heap.nodes.length + 1
  ArgumentScripts.Transition false false m Change.replace.statement t ∧
    t.id = m.id ∧ DescriptorScripts.functionAt t.heap fn = some .opaqueFunction ∧
    ∀ call, Get call (project t) t.id symbol (.object t.id) (project t).nodes.length
      (.normal (.object fn),project t)

theorem replaced {m t} (ok : replace m = some t) : Replaced m t := by
  unfold replace at ok
  obtain ⟨u,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  split at r
  · rename_i h
    cases r
    exact ⟨(changed a).1,(changed a).2,h,Indexed.get_data (of_decide_eq_true (ScopeEval.allowed b))⟩
  · cases r

end JsProof.Test262.ArgumentIteratorFrames
