import FlowTypedArrayFactoryBuild

/-!
The host action first reads .buffer on the original receiver.
It changes the backing capacity while preserving the typed view and
buffer object identity. An already detached input is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayFactoryComposition
open Objects TypedArrays TypedArraySetup Flow.Linear
open TypedArrayFamily (Factory address)
open TypedArrayStates (Layout target targetId bufferId)
open DataViewFlow (Trace)
variable {q : Request} {kind : Element} {f : Factory} {x y : Extent}
  {xs ys : List Action} {w : Witness}


open TypedArrayInstances (Getter)
open TypedArrayBrands (enter)

def detachView (l : Layout) : Code Capacity Unit :=
  .read fun cap =>
    match cap with
    | .detached => .blocked "already detached"
    | .live n =>
      fetch (enter (l.store (.live n)) target [] Getter.buffer.entry.route) fun observed =>
        match observed with
        | .returned (.object id) =>
          Flow.Linear.require (id = bufferId) <|
          fetch ((l.store cap).node id) fun node =>
            match node with
            | .allocated (.buffer (.live _)) => .write .detached (.done ())
            | _ => .blocked "not a live backing buffer"
        | _ => .blocked "missing backing object"

theorem release {l : Layout} {n : Nat} {t : Capacity} :
    Trace (detachView l) (.live n) () t ↔ Detached l n ∧ t = .detached := by
  have ok := TypedArraySetup.detach l n
  rw [Trace,Flow.VM.execution_iff,detachView,Flow.Runs.read_iff]
  dsimp only
  rw [ok.readBuffer]
  dsimp only [fetch]
  rw [require_iff,ok.before]
  constructor
  · rintro ⟨_,last⟩
    cases Flow.Runs.write_iff.mp last
    exact ⟨ok,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨rfl,.write .done⟩

theorem no_repeat {l : Layout} {t : Capacity} :
    ¬ Trace (detachView l) .detached () t := by
  rw [Trace,Flow.VM.execution_iff,detachView,Flow.Runs.read_iff]
  intro impossible
  cases impossible

def ifRequested (q : Request) (kind : Element) (f : Factory) (detached : Bool) : Code Unit Unit :=
  if detached then
    (isolate (.live (q.capacity kind)) (detachView (q.layout kind f))).bind fun _ => .done ()
  else .done ()

theorem ifRequested_iff {gone : Bool} :
    Trace (ifRequested q kind f gone) () () () ↔
      (gone = true → Detached (q.layout kind f) (q.capacity kind)) := by
  cases gone with
  | false => exact ⟨(fun _ bad => by cases bad),fun _ => Flow.VM.execution_iff.mpr .done⟩
  | true =>
    rw [ifRequested,ite_eq_left rfl,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟨⟩,t⟩,⟨⟩,first,_⟩ _
      exact (release.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp first).1)).1
    · intro ok
      exact ⟨((),.detached),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
        (release.mpr ⟨ok rfl,rfl⟩),rfl⟩,.done⟩

end JsProof.Test262.TypedArrayFactoryComposition
