import FlowClassStringVisitExtend

/-! Fresh flags are initialized in declaration order. This stage creates the original empty object before any of its property initializers. -/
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

def init (name : String) : Code Unit :=
  .read fun h => .write (remember name (.primitive (.flag false)) h) (.done ())

abbrev beginFlags := Flow.Series.compile init

theorem flags_iff {h names t} : Runs machine (beginFlags names) h () t ↔ flags h names = t := by
  induction names generalizing h with
  | nil => exact Flow.Series.empty
  | cons n ns ih =>
    rw [beginFlags,Flow.Series.cons,flags]
    constructor
    · rintro ⟨_,head,tail⟩
      rw [init,Runs.read_iff,Runs.write_iff] at head
      cases head
      exact ih.mp tail
    intro ok
    exact ⟨_,.read (.write .done),ih.mpr ok⟩

def start : Frame := ⟨StringScripts.initial,[]⟩

def initialObject (names : List String) : Task ObjectId :=
  heap.embed ((beginFlags names).bind fun _ => allocate (proto 0))

theorem initial_iff {names i t} :
    Runs machine (initialObject names) start i t ↔
      ∃ u, (flags StringScripts.initial names).allocate (proto 0) = (i,u) ∧ t = ⟨u,[]⟩ := by
  rw [initialObject,heap.frame]
  constructor
  · rintro ⟨u,run,rfl⟩
    obtain ⟨_,_,created,allocated⟩ := Runs.bind_iff.mp run
    cases flags_iff.mp created
    exact ⟨u,allocate_iff.mp allocated,rfl⟩
  rintro ⟨u,made,rfl⟩
  exact ⟨u,.bind (flags_iff.mpr rfl) (allocate_iff.mpr made),rfl⟩

end JsProof.Test262.StringVisit.VisitFlow
