import FlowResizeBorrowedSliceOrder
import FlowLinearPaired

/-! Preserve both the observable result heap and the source byte
image across repeated calls. A change by valueOf affects subsequent
queries. The terminal assertion reads the final byte length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open IteratorResizeSlice (reset)
open IteratorSearch (argument start update)
open TypedResizeComposition (snapshot snapshot_iff adjust adjust_iff)
variable {c : Scenario} {q : Check} {qs : List Check}
open Flow.Linear (isolate_iff)

abbrev Logical := Buffer × Memory

def command (c : Scenario) (e : Element) (q : Check) : Code Logical Unit :=
  .read fun state =>
  (isolate state.2 (invoke (c.input state.1) (format e).big q.args q.want)).bind fun out =>
    .write (state.1.after c.edit.size,out.2) (.done ())

def schedule (c : Scenario) (e : Element) (le : Bool) :
    Flow.Linear.Paired.Program Logical Block Check where
  valid p b := Trace (snapshot e le p.1 b) () () ()
  step p b q r u := Step c e le p.1 p.2 b q r.2 u ∧ r.1 = p.1.after c.edit.size
  code := command c e
  projects := by
    rintro p b q ⟨s,t⟩ u _ ⟨done,eq⟩
    dsimp only at eq
    subst s
    obtain ⟨_,ran⟩ := done.result
    exact .read (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,
      .write .done⟩)

def Path (c : Scenario) (e : Element) (le : Bool) := Flow.Linear.Paired.Path (schedule c e le)
variable {first last : Logical}

theorem trace (path : Path c e le first b qs last after) :
    Trace (Flow.Series.compile (command c e) qs) first () last :=
  Flow.Linear.Paired.trace path

theorem append {more : List Check} :
    Path c e le first b (qs ++ more) last after ↔
      ∃ mid t, Path c e le first b qs mid t ∧ Path c e le mid t more last after :=
  Flow.Linear.Paired.append

def Finished (c : Scenario) (e : Element) (le : Bool) (s : Buffer) (h : Memory)
    (b : Block) (qs : List Check) :=
  ∃ last after, Path c e le (s,h) b qs last after ∧ after.size = c.finalSize*e.bytes

theorem steps_iff (image : Image e le s b) :
    Finished c e le s h b qs ↔ IteratorResizeSlice.Steps c e le s h b qs := by
  induction qs generalizing s h b with
  | nil =>
    constructor
    · rintro ⟨_,_,⟨_,rfl,rfl⟩,size⟩
      exact .done size
    · intro ok
      cases ok with
      | done size => exact ⟨_,_,⟨snapshot_iff.mpr image,rfl,rfl⟩,size⟩
  | cons q qs ih =>
    constructor
    · rintro ⟨_,_,⟨_,⟨s',t⟩,after,⟨one,eq⟩,tail⟩,size⟩
      dsimp only at eq
      subst s'
      exact .call (step_iff.mp one) ((ih (snapshot_iff.mp one.retained)).mp ⟨_,_,tail,size⟩)
    · intro ok
      cases ok with
      | @call _ _ _ _ t after _ one tail =>
        obtain ⟨last,u,path,size⟩ := (ih one.retained).mpr tail
        exact ⟨last,u,⟨snapshot_iff.mpr image,(_,t),after,⟨step_iff.mpr one,rfl⟩,path⟩,size⟩

end JsProof.Test262.BorrowedSlice
