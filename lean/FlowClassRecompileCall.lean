import FlowClassRecompileConvert

/-! Read a branded pattern's original data slots directly. A second flags
    argument then fails before conversion. Missing receiver brands also
    fail without inspecting either argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Recompile
open Objects
open Objects.RegExpRecompile
open Values (Text)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (machine effect sequence fetch Cell)
variable {α S : Type}
variable {port : Port α S} {r : Runtime α S}

def choose (port : Port α S) (r : Runtime α S) (i : ObjectId)
    (p f : Objects.Value) : Code α S Exit :=
  .read fun m =>
    match m.read p with
    | some desc =>
      if f = .undef then checkSyntax port r i desc.source desc.flags
      else .done .typeError
    | none => operands port r i p f

theorem choose_iff (ok : Models port r) {i m p f a t} :
    Runs machine (choose port r i p f) m a t ↔ Parameters r m i p f (a,t) := by
  rw [choose,Runs.read_iff]
  constructor
  · intro ran
    cases read : m.read p <;> rw [read] at ran
    · exact .convert read ((operands_iff ok).mp ran)
    dsimp only at ran
    by_cases absent : f = .undef
    · rw [ite_eq_left absent] at ran
      exact .clone read absent ((checkSyntax_iff ok).mp ran)
    rw [ite_eq_right absent] at ran
    cases ran; exact .denied read absent
  intro entered
  cases entered with
  | clone read absent done =>
    rw [read]
    dsimp only
    rw [ite_eq_left absent]
    exact (checkSyntax_iff ok).mpr done
  | denied read present =>
    rw [read]
    dsimp only
    rw [ite_eq_right present]
    exact .done
  | convert read steps =>
    rw [read]
    exact (operands_iff ok).mpr steps

def invoke (port : Port α S) (r : Runtime α S) (recv p f : Objects.Value) : Code α S Exit :=
  .read fun m =>
    match require m recv with
    | none => .done .typeError
    | some i => choose port r i p f

theorem invoke_iff (ok : Models port r) {recv p f m a t} :
    Runs machine (invoke port r recv p f) m a t ↔ Compiled r m recv p f (a,t) := by
  rw [invoke,Runs.read_iff]
  constructor
  · intro ran
    cases brand : require m recv <;> rw [brand] at ran
    · cases ran; exact .missing brand
    exact .branded brand ((choose_iff ok).mp ran)
  intro done
  cases done with
  | missing brand => rw [brand]; exact .done
  | branded brand steps => rw [brand]; exact (choose_iff ok).mpr steps

theorem invoked (ok : Models port r) (recv p f) :
    Effect.Implements machine (invoke port r recv p f) (fun m => compile r m recv p f) :=
  fun {_ _ _} => (invoke_iff ok).trans compiled_iff.symm

end JsProof.Flow.Recompile
