import FlowClassSortRegister

/-! Script equivalence includes closure identity and the full node table
    at an arbitrary split, including the midpoint used by segmented replay. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def command : Statement → Program Unit
  | .comparator id direction => comparator id direction
  | .accessor base k hook => accessor base k hook
  | s => .read fun w => heap.embed (ordinary w.table s)

theorem embedded (s w) :
    effect (heap.embed (ordinary w.table s)) w =
      ((ordinaryStep w.table w.heap s).map fun h => World.mk w.table h).map receipt := by
  rw [Flow.Linear.Cell.embedded,show heap.get w = w.heap from rfl,ordinary_effect]
  cases ordinaryStep w.table w.heap s <;> rfl

theorem command_effect (s w) : effect (command s) w = (step w s).map receipt := by
  cases s with
  | comparator id d => exact comparator_effect id d w
  | accessor base k x => exact accessor_effect base k x w
  | _ => dsimp only [command,effect,step]; exact embedded _ w

def Path (h : World) (ss : List Statement) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} :
    Path h (xs ++ ys) t ↔ ∃ mid, Path h xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append

theorem path_iff {h ss t} : Path h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff h ss t)

theorem checkpoint {h xs ys t mid} (head : execute h xs = some mid) :
    Path h (xs ++ ys) t ↔ Path h xs mid ∧ Path mid ys t := by
  rw [append]
  constructor
  · rintro ⟨u,first,last⟩
    cases Option.some.inj (head.symm.trans ((execute_iff h xs u).mpr (path_iff.mp first)))
    exact ⟨first,last⟩
  · exact fun both => ⟨mid,both⟩

def Checked (withCompare : Bool) (ss : List Statement) : Prop :=
  admitted withCompare ss = true ∧ ∃ t, Path start ss t

theorem checked_iff {withCompare ss} : Checked withCompare ss ↔ Completes withCompare ss := by
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mp ran⟩
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mpr ran⟩

theorem split {withCompare ss mid} (head : execute start (before ss) = some mid) :
    Checked withCompare ss ↔ admitted withCompare ss = true ∧
      ∃ t, Path start (before ss) mid ∧ Path mid (after ss) t := by
  have full : before ss ++ after ss = ss := List.take_append_drop _ _
  constructor
  · rintro ⟨ok,t,ran⟩
    rw [← full] at ran
    exact ⟨ok,t,(checkpoint head).mp ran⟩
  · rintro ⟨ok,t,ran⟩
    refine ⟨ok,t,?_⟩
    rw [← full]
    exact (checkpoint head).mpr ran

def Pass (withCompare strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (ArrayBlocks.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Checked withCompare ss

theorem pass_iff {withCompare strictMode effective} :
    Pass withCompare strictMode effective ↔ SortScripts.Pass withCompare strictMode effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.SortScripts.SortFlow
