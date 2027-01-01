import FlowClassSymbolRegistryStep

/-! Instantiate the symbolic history on an arbitrary earlier agent pool.
    Replay the oldest event first, reusing each existing key identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

abbrev PoolCode := Flow.Linear.Code Pool

def resolveCell (x : Cell) : PoolCode Objects.SymbolId :=
  .read fun h =>
    match Symbols.find x h with
    | some i => .done i
    | none => .write (x :: h) (.done (Symbols.next h))

theorem resolved (x h) : effect (resolveCell x) h = some (reserve x h) := by
  rw [resolveCell,effect,reserve]
  cases Symbols.find x h <;> rfl

def realize : Journal → PoolCode Unit
  | [] => .done ()
  | e :: es => (realize es).bind fun _ =>
    (resolveCell (e.cell es.length)).bind fun _ => .done ()

theorem realized (hist prior) :
    effect (realize hist) prior = some ((),replay prior hist) := by
  induction hist with
  | nil => rfl
  | cons e es ih =>
    rw [realize,sequence,ih]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,resolved]
    rfl

def Replayed (prior : Pool) (hist : Journal) (actual : Pool) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (realize hist) prior) (Flow.VM.start (.done ()) actual)

theorem replayed_iff {prior hist actual} :
    Replayed prior hist actual ↔ actual = replay prior hist := by
  rw [Replayed,Flow.Linear.trace_iff,realized]
  constructor <;> intro eq <;> cases eq <;> rfl

theorem reuses {prior hist h k i} (tr : Replayed prior hist h)
    (old : Symbols.find (.registered k) h = some i) :
    Flow.Runs machine (resolveCell (.registered k)) h i h ∧
    Replayed prior (.intern k :: hist) h := by
  refine ⟨?_,?_⟩
  · rw [Flow.Linear.runs_iff,resolved,reserve,old]
  · have eq := replayed_iff.mp tr
    subst h
    exact replayed_iff.mpr (existing old).symm

theorem fresh {prior hist h} (earlier : Earlier prior)
    (tr : Replayed prior hist h) (desc : Option Text) :
    Replayed prior (.create desc :: hist) (.localId hist.length desc :: h) ∧
    ∀ x i, Symbols.find x h = some i → i ≠ Symbols.next h := by
  have eq := replayed_iff.mp tr
  subst h
  exact ⟨replayed_iff.mpr (creates earlier hist desc).symm,(creates_fresh earlier hist desc).2⟩

def Evidence (s : State) : Prop :=
  0 < s.assertions ∧ ∀ prior, Earlier prior →
    Replayed prior s.history (replay prior s.history) ∧ Interprets prior s.history ∧
    Visits (Entry.Agrees prior) s.log

theorem evidence_iff {s} :
    Evidence s ↔ 0 < s.assertions ∧ ∀ prior, Earlier prior →
      Interprets prior s.history ∧ Visits (Entry.Agrees prior) s.log := by
  constructor
  · exact fun h => ⟨h.1,fun _ earlier => (h.2 _ earlier).2⟩
  · exact fun h => ⟨h.1,fun _ earlier => ⟨replayed_iff.mpr rfl,h.2 _ earlier⟩⟩

end JsProof.Test262.SymbolRegistryScript.RegistryFlow
