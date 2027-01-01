import FlowClassReservedInstall

/-! A failing prefix consumes the whole class evaluation. The suffix
    executes only after a normal prefix and sees the exact prior heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedReserved.ReservedFlow
open Values Objects Classes.ClassFlow
open Objects.Properties (define define_iff rejected_iff)
open Classes (Store)
open ComputedOrder (Frame)
open ComputedOrder.OrderFlow (unpack repack)
open Flow (Runs)

variable {h t : Store} {f : Frame}

def tail (f : Frame) (ds : List Definition) : Exit → ProgramStep Exit
  | .normal => members f ds
  | .denied => .done .denied

variable {xs ys : List Definition} {out : Exit}

theorem append_iff :
    Runs machine (members f (xs ++ ys)) h out t ↔
      ∃ e mid, Runs machine (members f xs) h e mid ∧ Runs machine (tail f ys e) mid out t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · exact fun ran => ⟨.normal,h,.done,ran⟩
    · rintro ⟨_,_,entry,last⟩
      cases entry
      exact last
  | cons x xs ih =>
    rw [List.cons_append,members,Runs.bind_iff]
    constructor
    · rintro ⟨e,_,one,rest⟩
      cases e with
      | normal =>
        obtain ⟨_,_,more,last⟩ := ih.mp rest
        exact ⟨_,_,Runs.bind_iff.mpr ⟨_,_,one,more⟩,last⟩
      | denied =>
        cases rest
        exact ⟨.denied,_,Runs.bind_iff.mpr ⟨_,_,one,.done ..⟩,.done ..⟩
    · rintro ⟨_,_,left,right⟩
      obtain ⟨e,_,one,more⟩ := Runs.bind_iff.mp left
      cases e with
      | normal => exact ⟨_,_,one,ih.mpr ⟨_,_,more,right⟩⟩
      | denied => cases more; exact ⟨_,_,one,right⟩

theorem failed (ok : Runs machine (members f xs) h .denied t) :
    ∃ (d : Definition) (old : Store) (id : ObjectId) (o : Object), d ∈ xs ∧
      d.kind.allocate f old = (id,t) ∧ t.node (d.target f) = some o ∧
      ¬ ∃ updated, Properties.Applied o d.name.key (d.kind.fields id) updated :=
  Evaluation.failure (members_iff.mp ok)

end JsProof.Test262.ComputedReserved.ReservedFlow
