import FlowTypedViewOpen

/-! The logical cell projection and the physical byte block travel
together. Recheck the complete decoded image at command boundaries.
A successful move updates both components with the same requested size. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
open Flow.Linear (isolate isolate_iff require require_iff)
open Flow (Runs)
open Objects.Resizable (Resize)
open IteratorResize (Image)

abbrev State := Buffer × Block
variable {u : State} {m : Nat}

def verify (code : Code Unit Unit) : Code State Unit :=
  (isolate () code).bind fun _ => .done ()

theorem verify_iff {code : Code Unit Unit} {w : State} :
    Trace (verify code) w () u ↔ Trace code () () () ∧ w = u := by
  rw [verify,Trace,Flow.VM.execution_iff,Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟨⟩,⟨⟩⟩,_,one,last⟩
    cases last; exact isolate_iff.mp one
  · exact fun ok => ⟨((),()),_,isolate_iff.mpr ok,.done⟩

def image (e : Element) (le : Bool) : Code State Unit :=
  .read fun w => verify (snapshot e le w.1 w.2)

theorem image_iff :
    Trace (image e le) (s,b) () u ↔ Image e le s b ∧ (s,b) = u := by
  rw [image,Trace,Flow.VM.execution_iff,Runs.read_iff,← Flow.VM.execution_iff]
  exact verify_iff.trans (and_congr snapshot_iff Iff.rfl)

def natural (n : Nat) : Code Unit Unit :=
  match Objects.DataViews.toIndex (.ofNat n) with
  | .ok m => require (m = n) (.done ())
  | .error _ => .blocked "index conversion failed"

theorem natural_iff : Trace (natural n) () () () ↔ TypedGetter.Exact n := by
  rw [natural,TypedGetter.Exact,Trace,Flow.VM.execution_iff]
  cases Objects.DataViews.toIndex (.ofNat n) with
  | error => exact ⟨fun t => (by cases t),fun no => (nomatch no)⟩
  | ok m =>
    rw [require_iff,Except.ok.injEq]
    exact ⟨And.left,fun eq => ⟨eq,.done⟩⟩

def move (e : Element) (n : Nat) : Code State Unit :=
  (verify (natural (n*e.bytes))).bind fun _ =>
    .read fun w =>
      (isolate w.2 (adjust 0 (n*e.bytes) true)).bind fun
        | (true,t) => .write (w.1.after n,t) (.done ())
        | (false,_) => .blocked "resize did not complete"

theorem move_iff :
    Trace (move e n) (s,b) () u ↔ TypedGetter.Exact (n*e.bytes) ∧
      ∃ c, Resize 0 b (n*e.bytes) true (true,c) ∧ (s.after n,c) = u := by
  rw [move,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,one,last⟩
    obtain ⟨exact_,rfl⟩ := verify_iff.mp (Flow.VM.execution_iff.mpr one)
    obtain ⟨⟨ok,c⟩,_,ran,commit⟩ := Runs.bind_iff.mp (Runs.read_iff.mp last)
    obtain ⟨resized,rfl⟩ := isolate_iff.mp ran
    cases ok with
    | false => cases commit
    | true =>
      cases Runs.write_iff.mp commit
      exact ⟨natural_iff.mp exact_,c,adjust_iff.mp (Flow.VM.execution_iff.mpr resized),rfl⟩
  · rintro ⟨width,c,resize,rfl⟩
    exact ⟨(),_,Flow.VM.execution_iff.mp (verify_iff.mpr ⟨natural_iff.mpr width,rfl⟩),
      .read (Runs.bind_iff.mpr ⟨(true,c),_,isolate_iff.mpr
        ⟨Flow.VM.execution_iff.mp (adjust_iff.mpr resize),rfl⟩,.write .done⟩)⟩

end JsProof.Test262.TypedViewComposition
