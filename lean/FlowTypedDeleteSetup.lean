import FlowTypedDeleteTrace
import FlowTypedIndexSetup
import FlowLinearChange

/-! Build the initial prototype in own-key order, then repeat the same
installation to check the stable shared state. An ordinary prologue can
modify the local receiver before a host detachment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayDeleteComposition
open TypedArrayDelete
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {a : Snapshot} {h t : Store} {strict : Bool} {arg : Text}
variable {p : TypedArrayDelete.Program} {o u : Object}

def plantOne (key : Key) := TypedArrayIndexComposition.define key (trap 4) false

theorem plant_iff {keys : List Key} :
    Flow.Runs machine (Flow.Series.compile plantOne keys) o () u ↔ Planted o keys u := by
  induction keys generalizing o with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro done; cases done; rfl
  | cons k ks ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,now,rest⟩
      obtain ⟨⟨n,tag⟩,_,defined⟩ := TypedArrayIndexComposition.define_iff.mp now
      exact .cons tag defined (ih.mp rest)
    · intro done
      cases done with
      | cons tag defined rest =>
        exact ⟨_,TypedArrayIndexComposition.define_iff.mpr
          ⟨⟨_,tag⟩,fun no => (by cases no),defined⟩,ih.mpr rest⟩

def install : Seed → Code Object Unit
  | .empty => .done ()
  | .named k v => require (TypedArrayOrdinary.allowed k = true) <|
      Flow.Linear.update fun obj => Objects.Properties.define obj k (.full (.fresh (.primitive v)))
  | .traps keys => Flow.Series.compile plantOne (order keys)

theorem install_iff {seed : Seed} :
    Flow.VM.Trace expansion (Flow.VM.start (install seed) o) (Flow.VM.start (.done ()) u) ↔
    Installed o seed u := by
  rw [Flow.VM.execution_iff]
  cases seed with
  | empty =>
    constructor
    · intro run; cases run; exact .empty
    · intro ok; cases ok; exact .done
  | traps keys =>
    rw [install,plant_iff]
    constructor
    · exact Installed.traps
    · intro ok; cases ok with | traps planted => exact planted
  | named k v =>
    rw [install,Flow.Linear.require_iff,Flow.Linear.store_iff,Flow.Linear.update_eq]
    constructor
    · exact fun ⟨legal,applied⟩ => .named legal (Objects.Properties.define_iff.mp applied)
    · intro ok
      cases ok with
      | named legal applied => exact ⟨legal,Objects.Properties.define_iff.mpr applied⟩

def Entered (p : TypedArrayDelete.Program) (h : Store) :=
  ∃ o : Object,
    Flow.VM.Trace expansion (Flow.VM.start (install p.initial) {}) (Flow.VM.start (.done ()) o) ∧
    Flow.VM.Trace expansion (Flow.VM.start (install p.initial) o) (Flow.VM.start (.done ()) o) ∧
    TypedArrayOrdinaryComposition.Trace [] (frame o) p.prologue h ∧ h.extra.detached = p.detach

theorem entered_iff : Entered p h ↔ TypedArrayDelete.Entered p h := by
  constructor
  · rintro ⟨obj,start,again,run,off⟩
    obtain ⟨legal,steps⟩ := TypedArrayOrdinaryComposition.trace_iff.mp run
    exact ⟨legal,off,obj,install_iff.mp start,install_iff.mp again,steps⟩
  · rintro ⟨legal,off,obj,start,again,steps⟩
    exact ⟨obj,install_iff.mpr start,install_iff.mpr again,
      TypedArrayOrdinaryComposition.trace_iff.mpr ⟨legal,steps⟩,off⟩

end JsProof.Test262.TypedArrayDeleteComposition
