import FlowLinear
import FlowSeries

/-! A logical store can omit physical evidence such as bytes outside
a live view. Keep that evidence in a second store with a verified
boundary at each command. The projection theorem compiles the entire
logical command list to one trace, retaining its exact final store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Paired
variable {W D C : Type}

structure Program (W D C : Type) where
  valid : W → D → Prop
  step : W → D → C → W → D → Prop
  code : C → Code W Unit
  projects : ∀ {s a c t b}, valid s a → step s a c t b → Runs machine (code c) s () t

def Path (p : Program W D C) : W → D → List C → W → D → Prop
  | s,a,[],t,b => p.valid s a ∧ s = t ∧ a = b
  | s,a,c::xs,t,b => p.valid s a ∧ ∃ u d, p.step s a c u d ∧ Path p u d xs t b

variable {p : Program W D C} {s t : W} {a b : D} {xs ys : List C}

theorem trace (ok : Path p s a xs t b) :
    VM.Trace expansion (VM.start (Series.compile p.code xs) s) (VM.start (.done ()) t) := by
  rw [VM.execution_iff]
  induction xs generalizing s a with
  | nil => exact Series.empty.mpr ok.2.1
  | cons c xs ih =>
    obtain ⟨start,u,d,first,rest⟩ := ok
    exact Series.cons.mpr ⟨u,p.projects start first,ih rest⟩

theorem finish (ok : Path p s a xs t b) : p.valid t b := by
  induction xs generalizing s a with
  | nil =>
    obtain ⟨valid,rfl,rfl⟩ := ok
    exact valid
  | cons c xs ih =>
    obtain ⟨_,_,_,_,rest⟩ := ok
    exact ih rest

theorem append :
    Path p s a (xs ++ ys) t b ↔ ∃ u d, Path p s a xs u d ∧ Path p u d ys t b := by
  induction xs generalizing s a with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro ok
      have valid : p.valid s a := by cases ys <;> exact ok.1
      exact ⟨s,a,⟨valid,rfl,rfl⟩,ok⟩
    · rintro ⟨_,_,⟨_,rfl,rfl⟩,rest⟩; exact rest
  | cons c xs ih =>
    rw [List.cons_append,Path]
    constructor
    · rintro ⟨valid,_,_,one,tail⟩
      obtain ⟨_,_,left,right⟩ := ih.mp tail
      exact ⟨_,_,⟨valid,_,_,one,left⟩,right⟩
    · rintro ⟨_,_,⟨valid,_,_,one,left⟩,right⟩
      exact ⟨valid,_,_,one,ih.mpr ⟨_,_,left,right⟩⟩

theorem logical_unique {t' : W} {b' : D}
    (first : Path p s a xs t b) (second : Path p s a xs t' b') : t = t' :=
  Prod.mk.inj (Option.some.inj ((trace_iff.mp (trace first)).symm.trans (trace_iff.mp (trace second)))) |>.2

end JsProof.Flow.Linear.Paired
