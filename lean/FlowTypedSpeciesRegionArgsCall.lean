import FlowTypedSpeciesInstall
import FlowTypedSpeciesReturn
import Test262TypedSpeciesRegionArgs

/-! Compare the actual arguments of the constructed view. Record the
receiver and argument list before testing the count, so a padded call
can fail at the count check even when the indexed values coincide. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesRegionArgsComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesRegionArgs
open TypedArraySetup (tracks)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition (Code allocate_iff)
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)

variable {n : Nat} {extra : Bool} {out : Objects.Completion V} {p : TypedSpeciesRegionArgs.Program}

def inspect (ys : List V) : Code (Objects.Completion V) :=
  .read fun s => match s.extra.calls with
  | [⟨id,receiver,xs⟩] =>
    require (id = customId ∧ receiver = .object receiverId) <|
      if xs.length = ys.length then require (xs = ys) (.done (.normal .undef))
      else .done (.throwValue TypedSpecies.error)
  | _ => .blocked "expected a single species construction"

theorem inspect_iff {xs ys : List V} :
    Flow.Runs machine (inspect ys) (capture xs stored) out (capture xs stored) ↔
      Checks xs ys (capture xs stored) out := by
  rw [inspect,Flow.Runs.read_iff]
  change Flow.Runs machine (require (A := Objects.Completion V) (customId = customId ∧
    (Objects.Value.object receiverId) = .object receiverId)
    (if xs.length = ys.length then require (xs = ys) (.done (.normal .undef))
     else .done (.throwValue TypedSpecies.error))) _ _ _ ↔ _
  rw [Flow.Linear.require_iff]
  constructor
  · rintro ⟨_,ran⟩
    by_cases same : xs.length = ys.length
    · rw [ite_eq_left same,Flow.Linear.require_iff] at ran
      obtain ⟨matchArgs,result⟩ := ran
      cases result
      exact .pass matchArgs (instance_of _)
    · rw [ite_eq_right same] at ran
      cases ran
      exact .lengthError same
  · intro checks
    refine ⟨⟨rfl,rfl⟩,?_⟩
    cases checks with
    | pass eq => rw [ite_eq_left (congrArg List.length eq)]; exact Flow.Linear.require_iff.mpr ⟨eq,.done⟩
    | lengthError ne => rw [ite_eq_right ne]; exact .done

def invoke (a : TypedSpecies.Input) (k : Element) (f : Factory) (n : Nat) (extra : Bool) :
    Code (Objects.Completion V) :=
  let args := region (original a k f) a.cells.length
  let dst := sliced k (tracks f) n
  (TypedSpeciesComposition.allocate customId args dst (capture (observed extra args))
    (original a k f)).bind fun returned =>
      require (returned = .normal dst) (inspect (expected k (tracks f) n))

def Recorded (a : TypedSpecies.Input) (k : Element) (f : Factory) (n : Nat)
    (extra : Bool) (out : Objects.Completion V) :=
  Flow.VM.Trace expansion (Flow.VM.start (invoke a k f n extra) stored)
    (Flow.VM.start (.done out) (capture (observed extra (selected k (tracks f) n)) stored))

theorem recorded_iff (req : Requested a k f n) :
    Recorded a k f n extra out ↔ Created a k f n extra ∧ assertions k (tracks f) n extra out := by
  rw [Recorded,Flow.VM.execution_iff,invoke,req.computed,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,mid,create,more⟩
    obtain ⟨rfl,ran⟩ := Flow.Linear.require_iff.mp more
    have exactCall := (created a k f n extra).2.1
    have eq := (Prod.mk.inj (Option.some.inj ((Flow.Linear.runs_iff.mp create).symm.trans
      (Flow.Linear.runs_iff.mp (allocate_iff.mpr exactCall))))).2
    subst mid
    exact ⟨⟨forwarded ..,allocate_iff.mp create,rfl,instance_of _⟩,inspect_iff.mp ran⟩
  · rintro ⟨made,checked⟩
    exact ⟨_,_,allocate_iff.mpr made.2.1,Flow.Linear.require_iff.mpr ⟨rfl,inspect_iff.mpr checked⟩⟩

end JsProof.Test262.TypedSpeciesRegionArgsComposition
