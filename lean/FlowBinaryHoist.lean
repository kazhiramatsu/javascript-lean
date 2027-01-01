import FlowBinaryEffect
import FlowSeries

/-!
Instantiate declarations once across the complete Script. Function
creation precedes installation of its binding, while a bare declaration
leaves an existing binding in place. All other statements skip this pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {program xs ys : BinaryScript.Program}

def install (x : String) (v : V) : Code Unit :=
  .read fun h => .write (put h x v) (.done ())

theorem install_iff {name : String} :
    Flow.Runs sys (install name v) h () t ↔ put h name v = t := by
  rw [install,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,and_iff_right rfl]

def hoist : Statement → Code Unit
  | .hoisted x c =>
    .read fun h =>
      let (v,u) := generate h c
      .write u (install x v)
  | .declare x _ =>
    .read fun h => if (BinaryScript.lookup h x).isSome then .done () else install x .undef
  | _ => .done ()

def setup := Flow.Series.compile hoist

theorem setup_iff :
    Flow.Runs sys (setup program) h () t ↔ declareAll program h = t := by
  induction program generalizing h with
  | nil => exact Flow.Series.empty
  | cons a rest ih =>
    rw [setup,Flow.Series.cons]
    cases a with
    | hoisted name c =>
      constructor
      · rintro ⟨_,first,more⟩
        have atEntry := install_iff.mp (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp first))
        cases atEntry
        exact ih.mp more
      · intro ok
        exact ⟨_,.read (.write (install_iff.mpr rfl)),ih.mpr ok⟩
    | declare name init =>
      rw [declareAll]
      have binding {u : World} :
          Flow.Runs sys (hoist (.declare name init)) h () u ↔
            (if (BinaryScript.lookup h name).isSome then h else put h name .undef) = u := by
        rw [hoist,Flow.Runs.read_iff]
        cases (BinaryScript.lookup h name).isSome with
        | true => exact Flow.Runs.done_iff.trans (and_iff_right rfl)
        | false => exact install_iff
      constructor
      · rintro ⟨_,first,more⟩
        cases binding.mp first
        exact ih.mp more
      · intro ok
        exact ⟨_,binding.mpr rfl,ih.mpr ok⟩
    | _ =>
      constructor
      · rintro ⟨_,first,more⟩; cases first; exact ih.mp more
      · intro ok; exact ⟨_,.done,ih.mpr ok⟩

theorem setup_append : declareAll (xs ++ ys) h = declareAll ys (declareAll xs h) := by
  apply (setup_iff (sys:=isolated)).mp
  exact Flow.Series.append.mpr ⟨_,setup_iff.mpr rfl,setup_iff.mpr rfl⟩

theorem initial_iff :
    Flow.VM.Trace expansion (Flow.VM.start (setup program) initial)
      (Flow.VM.start (.done ()) t) ↔ start program = t :=
  Flow.VM.execution_iff.trans setup_iff

end JsProof.Test262.BinaryComposition
