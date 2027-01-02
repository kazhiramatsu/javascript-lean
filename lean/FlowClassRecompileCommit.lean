import FlowClassOrdinarySet
import FlowClassLinearScope
import ObjectRegExpRecompileOrder

/-! Recompilation places the new original source, flags and matcher in the
    internal table before a strict Set of lastIndex. The setter interface
    has access to the heap and no access to the private slot table. -/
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

abbrev Code (α S : Type) := Linear.Code (Memory α S)

def storage : Cell (Memory α S) (Heap S) where
  get m := m.heap
  put m h := {m with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

structure Port (α S : Type) where
  fire : Dispatcher S Empty Empty
  convert : Objects.Value → Code α S (Objects.Completion Text)

structure Models (port : Port α S) (runtime : Runtime α S) : Prop where
  calls : Dispatches machine port.fire runtime.call
  convert : ∀ v, Effect.Implements machine (port.convert v) (fun m => runtime.coerce m v)

variable {port : Port α S} {r : Runtime α S}

def resetIndex (port : Port α S) (i : ObjectId) : Code α S Exit :=
  (storage.embed (OrdinaryAccess.set port.fire i RegExpExec.lastKey positiveZero
    (.object i) 1)).bind fun result => .done (status i result)

def commit (port : Port α S) (i : ObjectId) (p : Slots α) : Code α S Exit :=
  .read fun m => .write (m.install i p m.heap) (resetIndex port i)

theorem committed (ok : Models port r) {m i p answer t} :
    Runs machine (commit port i p) m answer t ↔ Written r m i p (answer,t) := by
  rw [commit,Runs.read_iff,Runs.write_iff,resetIndex,Runs.bind_iff]
  constructor
  · rintro ⟨c,_,ran,done⟩
    obtain ⟨h,set,rfl⟩ := storage.frame.mp ran
    cases done
    exact ⟨c,h,Objects.set_iff.mpr ((OrdinaryAccess.set_iff ok.calls ..).mp set),rfl⟩
  rintro ⟨c,h,set,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨c,_,storage.frame.mpr ⟨h,(OrdinaryAccess.set_iff ok.calls ..).mpr
    (Objects.set_iff.mp set),rfl⟩,.done⟩

theorem retained (ok : Models port r) {m i p answer t}
    (ran : Runs machine (commit port i p) m answer t) :
    t.slots i = some p ∧ ∀ j, j ≠ i → t.slots j = m.slots j :=
  ((committed ok).mp ran).committed

def checkSyntax (port : Port α S) (r : Runtime α S) (i : ObjectId) (s f : Text) : Code α S Exit :=
  .read fun _ => fetch (r.classify s f) fun
    | .invalid => .done .syntaxError
    | .valid p => commit port i ⟨s,f,p⟩

theorem checkSyntax_iff (ok : Models port r) {m i s f answer t} :
    Runs machine (checkSyntax port r i s f) m answer t ↔ Finished r m i s f (answer,t) := by
  rw [checkSyntax,Runs.read_iff,← finished_iff,finish]
  cases r.classify s f with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some result =>
    cases result
    · exact (committed ok).trans write_iff.symm
    exact Effect.Implements.done _

end JsProof.Flow.Recompile
