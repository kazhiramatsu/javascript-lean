import FlowClassicForBudget
import FlowLinearIsolate
import Test262ClassicForDeepLaw

/-!
An inner statement sees an immutable row prefix and the accumulated
text. Its private counter cannot write the parent index. Each level
charges the last false test separately from its children.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForDeepComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForDeep (Child Bound Row width rows appended line text finished)
open ForOf (Exit Scalar)
open Values (Text)


abbrev Body := Row → Code Text Exit
abbrev FrameState := ClassicForDeep.Frame

def Implements (run : Body) (child : Child) :=
  ∀ path t, effect (run path) t = some (child path t)

def inside (run : Body) (path : Row) : Code FrameState Exit :=
  .read fun s => (isolate s.out (run (path ++ [s.index]))).bind fun result =>
    .write {s with out := result.2} (.done result.1)

variable {run : Body} {child : Child}

theorem inside_eq (ok : Implements run child) (path s) :
    effect (inside run path) s = some (ClassicForDeep.inside child path s) := by
  rw [inside,effect,sequence,isolate_eq,ok];rfl

theorem protected_index {s t : FrameState} {e : Exit} {path : Row}
    (tr : Trace (inside run path) s e t) : t.index = s.index := by
  rw [Trace,trace_iff,inside,effect,sequence,isolate_eq] at tr
  cases h : effect (run (path ++ [s.index])) s.out <;> rw [h] at tr
  · cases tr
  · cases tr;rfl

def counter (run : Body) (path : Row) (bound : Nat) : Actions FrameState where
  init := .read fun s => .write ⟨0,s.out⟩ (.done (.ok ()))
  copy := .done (.ok ())
  test := .read fun s => .done (.ok (.primitive (.flag (decide (0 < bound - s.index)))))
  body := inside run path
  increment := .read fun s => .write ⟨s.index+1,s.out⟩ (.done (.ok ()))

theorem counter_models (ok : Implements run child) (path bound) :
    Models (counter run path bound) (ClassicForDeep.counter child path bound).machine :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,inside_eq ok path,fun _ => rfl⟩

def level (run : Body) (path : Row) (bound : Nat) : Code Text Exit :=
  .read fun t => (isolate ⟨0,t⟩ (within (counter run path bound) [] (bound+1))).bind fun result =>
    .write result.2.out (.done result.1.2.finish)

theorem level_eq (ok : Implements run child) (path : Row) (bound : Nat) (t : Text) :
    effect (level run path bound) t =
      some (ClassicForDeep.release ((ClassicForDeep.counter child path bound).run ⟨0,t⟩).final) := by
  let c := ClassicForDeep.counter child path bound
  have fall := ClassicForDeep.falls child path bound
  have le : (c.run ⟨0,t⟩).tests ≤ bound+1 := ClassicForLabel.rank_limit fall _
  have ran := (execution_iff (counter_models ok path bound)).mpr
    (ClassicForLabel.execution fall ⟨0,t⟩)
  have trace := (within_iff (labels := [])).mpr ⟨_,le,ran⟩
  rw [level,effect,sequence,isolate_eq,trace_iff.mp trace]
  rfl

end JsProof.Test262.ClassicForDeepComposition
