import FlowClassRegExpInspect

/-! The current cursor and the heap persist between rows. A thrown
    conversion stops before constructing the expected array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpArray.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect resolves load load_effect assign assign_effect assigned)
open RegExpCursor.CursorFlow (ArrayResult prepare prepare_effect prepared request request_effect
  request_iff origin)
open RegExpCursor (Context)
open RegExpUnit (indexKey inputKey)

open RegExpOperand (update)
open RegExpCursor (invoke)

def finish (x : Row) : Objects.Completion V → Code Unit
  | .normal (.object i) => validateAt i x.expected
  | _ => .blocked "expected successful RegExp.exec array"

def command (c : Context) (x : Row) : Code Unit :=
  (prepare c.id x.reassigned).bind fun _ => (request c x.input).bind (finish x)

theorem command_effect (c x h) :
    effect (command c x) h = (step c h x).map receipt := by
  rw [command,step,sequence,prepare_effect]
  cases update h c.id x.reassigned with
  | none => rfl
  | some u =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,request_effect]
    cases invoke c .exec u x.input.eval with
    | none => rfl
    | some pair =>
      rcases pair with ⟨((_|i|_)|_),t⟩ <;> try rfl
      exact validate_effect i _ _

theorem command_iff {c x h w} : Runs machine (command c x) h () w ↔ Checked c h x w := by
  refine ⟨fun hit => checked ((Flow.Linear.Commands.exact_run (command_effect ..)).mp hit),?_⟩
  rintro ⟨u,i,t,ready,inv,ok⟩
  refine Flow.Runs.bind_iff.mpr ⟨(),u,prepared.mpr ready,?_⟩
  exact Flow.Runs.bind_iff.mpr ⟨.normal (.object i),t,request_iff.mpr inv,
    (validated_iff (origin inv)).mpr ok⟩

theorem interrupted {c x h u t e}
    (ready : RegExpOperand.Updated h c.id x.reassigned u)
    (inv : RegExpCursor.Invoked c .exec u x.input.eval (.throwValue e,t)) :
    Runs machine (prepare c.id x.reassigned) h () u ∧
    Runs machine (request c x.input) u (.throwValue e) t ∧
    effect (command c x) h = none := by
  have first := prepared.mpr ready
  have call := request_iff.mpr inv
  refine ⟨first,call,?_⟩
  rw [command,sequence,Flow.Linear.runs_iff.mp first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,Flow.Linear.runs_iff.mp call]
  rfl

open Flow.VM (Trace)
open Flow.Linear (expansion)

def Path (c : Context) (h : World) (xs : List Row) (w : World) :=
  Trace expansion (Flow.VM.start (Flow.Series.compile (command c) xs) h)
    (Flow.VM.start (.done ()) w)

theorem path_append {c h xs ys w} : Path c h (xs ++ ys) w ↔
    ∃ u, Path c h xs u ∧ Path c u ys w := Flow.Series.trace_append

theorem path_execute {c h xs w} : Path c h xs w ↔ execute c h xs = some w :=
  Flow.Linear.Commands.series_trace (walk := execute c) (run := step c)
    (command_effect c) (fun _ => rfl) (fun _ _ _ => rfl) xs

theorem path_iff {c h xs w} : Path c h xs w ↔ Executed c h xs w := by
  refine ⟨fun seen => executed (path_execute.mp seen),?_⟩
  rw [Path,Flow.VM.execution_iff]
  intro taken
  induction taken with
  | nil => exact Flow.Series.empty.mpr rfl
  | cons head _ ih => exact Flow.Series.cons.mpr ⟨_,command_iff.mpr head,ih⟩

end JsProof.Test262.RegExpArray.ArrayFlow
