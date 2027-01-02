import JModelAsyncMachine
import JModelSeries
import FlowSeries

/-!
A list of executable steps preserves every intermediate world. Projecting each step individually suffices for a path of weaker observations, while a two-way step characterization gives the reverse direction too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorSequence
open AsyncMachine (Ends relation)
open Flow.Linear (Code)
variable {S A : Type} {s t : S} {xs : List A}
  {p : A → Code S Unit} {edge : S → A → S → Prop}

def Sequence (p : A → Code S Unit) (s : S) (xs : List A) (t : S) :=
  Ends (Flow.Series.compile p xs) s () t

theorem cons {x : A} :
    Sequence p s (x::xs) t ↔ ∃ u, Ends (p x) s () u ∧ Sequence p u xs t := by
  rw [Sequence,relation,Flow.Series.cons]
  exact exists_congr fun _ => and_congr relation.symm relation.symm

theorem nil : Sequence p s [] t ↔ s = t := relation.trans Flow.Series.empty

theorem project (one : ∀ {s x t}, Ends (p x) s () t → edge s x t)
    (ran : Sequence p s xs t) : Series.Path edge s xs t := by
  induction xs generalizing s with
  | nil => exact Series.empty.mpr (nil.mp ran)
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := cons.mp ran
    exact Series.cons.mpr ⟨_,one first,ih rest⟩

theorem sequence_iff (one : ∀ {s x t}, Ends (p x) s () t ↔ edge s x t) :
    Sequence p s xs t ↔ Series.Path edge s xs t := by
  refine ⟨project (fun h => one.mp h),?_⟩
  intro path
  induction xs generalizing s with
  | nil => exact nil.mpr (Series.empty.mp path)
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := Series.cons.mp path
    exact cons.mpr ⟨_,one.mpr first,ih rest⟩

theorem shift {ys : List A} :
    Sequence p s (xs ++ ys) t ↔ ∃ u, Sequence p s xs u ∧ Sequence p u ys t :=
  Flow.Series.trace_append

theorem execute {run : S → List A → Option S} {step : S → A → Option S}
    (one : ∀ {s x t}, Ends (p x) s () t ↔ step s x = some t)
    (base : ∀ h, run h [] = some h)
    (next : ∀ h x xs, run h (x::xs) = (step h x).bind fun u => run u xs) :
    Sequence p s xs t ↔ run s xs = some t := by
  induction xs generalizing s with
  | nil => rw [nil,base,Option.some.injEq]
  | cons x xs ih =>
    rw [cons,next]
    constructor
    · rintro ⟨u,first,last⟩
      rw [one.mp first,Option.bind_some]
      exact ih.mp last
    · intro hit
      cases got : step s x with
      | none => rw [got] at hit; cases hit
      | some u =>
        rw [got,Option.bind_some] at hit
        exact ⟨u,one.mpr got,ih.mpr hit⟩

end JsProof.JSCert.Registered.IteratorSequence
