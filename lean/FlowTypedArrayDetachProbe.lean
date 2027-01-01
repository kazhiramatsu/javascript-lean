import FlowTypedArrayDetachDispatch

/-!
The post-detachment observation compares the actual getter result or
requires the declared TypeError and both flags for flagged arguments.
Every probe receives a fresh pair of flags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayDetachComposition
open Objects TypedArrays Flow.Linear TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayDetach
open TypedArrayInstances (Getter)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (build build_iff followed required detachView release)
variable {l : Layout} {name : String} {args : Arguments} {why : Reason}
  {fb : Calls Unit} {route : Route} {probe : TypedArrayDetach.Probe}
  {e : Element} {f : Factory} {pr : TypedArrayDetach.Program} {strict : Bool}


def flagsOK (a : Arguments) (s : Marks) : Bool :=
  match a with
  | .flagged .. => s.1 && s.2
  | _ => true

theorem flags_iff {s : Marks} :
    flagsOK args s = true ↔ ∀ x y, args = .flagged x y → s = (true,true) := by
  cases args
  case flagged x y =>
    constructor
    · intro h _ _ _
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact Prod.ext l r
    · intro h; rw [h x y rfl];rfl
  all_goals exact ⟨(fun _ _ _ no => by cases no),fun _ => rfl⟩

def expectThrow (fb : Calls Unit) (l : Layout) (name : String) (args : Arguments)
    (expected : ErrorName) : Code Unit Unit :=
  (invoke fb l name args).bind fun why =>
  (isolate (false,false) (effects fb l (why.effects l))).bind fun result =>
    Flow.Linear.require (expected = .typeError) <|
    Flow.Linear.require (flagsOK args result.2 = true) (.done ())

theorem throws_iff (align : l.offset % l.kind.bytes = 0) {error : ErrorName} :
    Trace (expectThrow fb l name args error) () () () ↔
      ∃ why, Invoked l name args why ∧ error = .typeError ∧
        ∀ x y, args = .flagged x y → flags l why = (true,true) := by
  rw [Trace,Flow.VM.execution_iff,expectThrow,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨why,⟨⟩,start,tail⟩
    obtain ⟨⟨⟨⟩,marks⟩,⟨⟩,steps,last⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨eq,check⟩ := require_iff.mp last
    have status := (effects_iff align).mp (Flow.VM.execution_iff.mpr (isolate_iff.mp steps).1)
    rw [← status] at check
    exact ⟨why,(invoke_iff align).mp (Flow.VM.execution_iff.mpr start),eq,
      flags_iff.mp (require_iff.mp check).1⟩
  · rintro ⟨why,inv,rfl,ok⟩
    exact ⟨why,(),Flow.VM.execution_iff.mp ((invoke_iff align).mpr inv),Flow.Runs.bind_iff.mpr
      ⟨((),flags l why),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (exact_flags fb align why),rfl⟩,
      require_iff.mpr ⟨rfl,require_iff.mpr ⟨flags_iff.mpr ok,.done⟩⟩⟩⟩

def observe (fb : Calls Unit) (l : Layout) : TypedArrayDetach.Probe → Code Unit Unit
  | .same g want =>
    (getValue fb l g).bind fun got =>
      Flow.Linear.require (Properties.same got (expectedValue l.kind want) = true) (.done ())
  | .raises name args want => expectThrow fb l name args want

theorem observed (align : l.offset % l.kind.bytes = 0) :
    Trace (observe fb l probe) () () () ↔ Passes l probe := by
  cases probe with
  | raises n a want =>
    rw [observe,throws_iff align]
    constructor
    · rintro ⟨_,run,rfl,ok⟩
      exact .raises run ok
    · intro p
      cases p with
      | raises run flags => exact ⟨_,run,rfl,flags⟩
  | same g want =>
    rw [Trace,Flow.VM.execution_iff,observe,joined]
    constructor
    · rintro ⟨got,⟨⟩,read,asserted⟩
      rw [get_eq] at read
      cases read
      have matched := (Properties.same_iff _ _).mp (require_iff.mp asserted).1
      exact .same matched (matched ▸ readValue l g)
    · intro p
      cases p with
      | same matched _ =>
        exact ⟨_,(),get_eq fb l g,require_iff.mpr ⟨(Properties.same_iff _ _).mpr matched,.done⟩⟩

end JsProof.Test262.TypedArrayDetachComposition
