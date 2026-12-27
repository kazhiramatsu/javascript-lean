import ObjectLineageErrors
import ObjectDefineProperties

/-!
Frame during the collection pass of ObjectDefineProperties. Getter
effects may allocate new objects, remember observations, write an outer
binding and throw. A hypothesis that they preserve previously allocated
nodes is explicit. It is discharged for the concrete Script callbacks.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Creation
open Properties Lineage

variable {S : Type} {h t u : Heap S} {hooks : Hooks S} {i fuel : Nat}
  {k : Key} {d : Fields} {f : Field}

def Stable (hooks : Hooks S) : Prop :=
  ∀ id receiver h, Kept h (hooks.call id receiver [] h).2

theorem same (h : Heap S) : Kept h h := fun _ _ node => node

theorem chain (a : Kept h t) (b : Kept t u) : Kept h u :=
  fun j o node => b j o (a j o node)

theorem read_kept {v desc result} (stable : Stable hooks)
    (observed : Read hooks.call h v desc result) : Kept h result.2 := by
  cases observed with
  | getter => exact stable _ _ _
  | _ => exact same _

theorem consume_heap (hooks : Hooks S) (d : Fields) (f : Field) (out : Outcome S Value) :
    (consume hooks d f out).2 = out.2 := by
  obtain ⟨result,t⟩ := out
  cases result with
  | normal v =>
    rw [consume]
    cases f.fill (hooks.callable t) d v <;> rfl
  | _ => rfl

theorem fetch_kept {result} (stable : Stable hooks)
    (observed : Fetch hooks i fuel h d f result) : Kept h result.2 := by
  cases observed with
  | skip => exact same _
  | read _ step => rw [consume_heap]; exact read_kept stable step

theorem converts_kept {fs result} (stable : Stable hooks)
    (observed : Converts hooks i fuel h d fs result) : Kept h result.2 := by
  induction observed with
  | done => rw [finish]; split <;> exact same _
  | next step _ ih => exact chain (fetch_kept stable step) ih
  | invalid step | abrupt step => exact fetch_kept stable step

theorem attrs_kept {v result} (stable : Stable hooks)
    (observed : toDescriptor hooks h fuel v = some result) : Kept h result.2 := by
  cases v with
  | object i =>
    have ran : convert hooks i fuel h {} order = some result := observed
    exact converts_kept stable (convert_iff.mp ran)
  | _ => cases observed; exact same _

theorem selected_kept {src out} (stable : Stable hooks)
    (extracted : extract hooks fuel h src k = some out) : Kept h out.2 := by
  rw [extract] at extracted
  cases node : h.node src with
  | none => rw [node] at extracted; cases extracted
  | some obj =>
    rw [node] at extracted
    dsimp only at extracted
    cases own : obj.own k with
    | none => rw [own] at extracted; cases extracted; exact same _
    | some desc =>
      rw [own] at extracted
      dsimp only at extracted
      split at extracted
      · cases got : readDescriptor hooks.call h (.object src) (some desc) with
        | mk r s =>
          have first : Kept h s := read_kept stable (read_iff.mpr got)
          rw [got] at extracted
          cases r with
          | typeError | throwValue => cases extracted; exact first
          | normal v =>
            change (toDescriptor hooks s fuel v).map (Outcome.map some) = some out at extracted
            cases second : toDescriptor hooks s fuel v with
            | none => rw [second] at extracted; cases extracted
            | some result =>
              rw [second] at extracted
              cases extracted
              exact chain first (attrs_kept stable second)
      · cases extracted; exact same _

theorem collection_kept {src keys out} (stable : Stable hooks)
    (observed : Collects hooks fuel src h keys out) : Kept h out.2 := by
  induction observed with
  | nil => exact same _
  | skip read _ ih | take read _ ih => exact chain (selected_kept stable read) ih
  | invalid read | abrupt read => exact selected_kept stable read

end JsProof.Objects.Creation
