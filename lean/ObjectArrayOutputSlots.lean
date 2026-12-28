import ObjectArrayCallbackTrace
import ObjectArrayOfWrites

/-!
Map and filter use CreateDataPropertyOrThrow. On an ordinary fresh
array each successful create installs a writable, enumerable,
configurable data slot, bypassing inherited setters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Output
open Values

open Iteration
open Assign (indexKey lengthKey)
variable {S : Type} {q : Loop S} {h t : Heap S} {s : Progress}
  {k i : Nat} {v x : Value} {r : Control}

def Created (h : Heap S) (i k : Nat) (v : Value) (t : Heap S) : Prop :=
  t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
  ∃ old after n, h.node i = some old ∧ t.node i = some after ∧
    Arrays.lengthOf old = some (n,true) ∧ old.own (indexKey k) = none ∧
    Arrays.Element old n true (indexKey k) (.full (.fresh v)) after ∧
    after.own (indexKey k) = some (.data v true true true) ∧
    Arrays.lengthOf after = some (max n (k+1),true) ∧
    ∀ key, key ≠ indexKey k → key ≠ lengthKey → after.own key = old.own key

theorem stored (next : Progress)
    (step : (ArrayFrom.arrayDefine h i k v).map (Outcome.map fun _ => Control.more next) =
      some (.normal r,t)) : r = .more next ∧ Created h i k v t := by
  obtain ⟨⟨status,_⟩,ok,result⟩ := Assign.map_some step
  cases status with
  | normal u => cases u; cases result; exact ⟨rfl,ArrayOf.installed ok⟩
  | _ => cases result

theorem mapped_slot (method : q.method = .map) (target : q.target = some i)
    (fresh : q.ops.create = ArrayFrom.arrayDefine)
    (done : q.result h s k x v = some (.normal r,t)) :
    r = .more s ∧ Created h i k v t := by
  rw [mapped method target,fresh] at done
  exact stored _ done

theorem filtered_slot (method : q.method = .filter) (target : q.target = some i)
    (fresh : q.ops.create = ArrayFrom.arrayDefine) (keep : truth v = true)
    (done : q.result h s k x v = some (.normal r,t)) :
    r = .more {s with outputIndex := s.outputIndex+1} ∧ Created h i s.outputIndex x t := by
  rw [selected method target keep,fresh] at done
  exact stored _ done

theorem rejected_slot (method : q.method = .filter) (skip : truth v = false)
    (done : q.result h s k x v = some (.normal r,t)) :
    r = .more s ∧ t = h := by
  rw [rejected method skip] at done
  cases done
  exact ⟨rfl,rfl⟩

theorem callback_value {step : Tick S} {fn : Invocation}
    (tick : q.tick h s k = some step) (called : step.event.call = some fn)
    (normal : step.result = .normal r) :
    ∃ x before v after,
      q.probe h step.event.index = some (.normal (some x),before) ∧
      q.ops.invoke before fn = some (.normal v,after) ∧
      q.result after s step.event.index x v = some (.normal r,step.heap) := by
  obtain ⟨x,before,⟨status,after⟩,read,_,run,result⟩ := actual_invocation tick called
  rw [normal] at result
  cases status with
  | normal v => exact ⟨x,before,v,after,read,run,result⟩
  | _ => cases result

theorem per_map {step : Tick S} {fn : Invocation}
    (method : q.method = .map) (target : q.target = some i)
    (fresh : q.ops.create = ArrayFrom.arrayDefine)
    (tick : q.tick h s k = some step) (called : step.event.call = some fn)
    (normal : step.result = .normal r) :
    ∃ before v after,
      q.ops.invoke before fn = some (.normal v,after) ∧
      Created after i step.event.index v step.heap := by
  obtain ⟨_,before,v,after,_,answer,result⟩ := callback_value tick called normal
  exact ⟨before,v,after,answer,(mapped_slot method target fresh result).2⟩

theorem per_filter {step : Tick S} {fn : Invocation}
    (method : q.method = .filter) (target : q.target = some i)
    (fresh : q.ops.create = ArrayFrom.arrayDefine)
    (tick : q.tick h s k = some step) (called : step.event.call = some fn)
    (normal : step.result = .normal r) :
    ∃ x before v after,
      q.probe h step.event.index = some (.normal (some x),before) ∧
      q.ops.invoke before fn = some (.normal v,after) ∧
      ((truth v = false ∧ r = .more s ∧ step.heap = after) ∨
        (truth v = true ∧ r = .more {s with outputIndex := s.outputIndex+1} ∧
          Created after i s.outputIndex x step.heap)) := by
  obtain ⟨x,before,v,after,read,answer,result⟩ := callback_value tick called normal
  refine ⟨x,before,v,after,read,answer,?_⟩
  cases test : truth v
  · exact .inl ⟨rfl,rejected_slot method test result⟩
  · exact .inr ⟨rfl,filtered_slot method target fresh test result⟩

end JsProof.Objects.ArrayCallback.Output
