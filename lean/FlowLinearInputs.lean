import FlowLinearPaired

/-! A command may read an auxiliary store whose successor is only
constrained pointwise. Attach its actual incoming value to each VM
instruction, with consecutive values certified by the transition,
then project the command list back to the user-supplied program. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Inputs
variable {W D C : Type}

structure Model (W D C : Type) where
  valid : W → D → Prop
  step : W → D → C → W → D → Prop
  code : D → C → Code W Unit
  projects : ∀ {s a c t b}, valid s a → step s a c t b → Runs machine (code a c) s () t

def annotated (p : Model W D C) : Paired.Program W D (D × C) where
  valid := p.valid
  step s a cmd t b := cmd.1 = a ∧ p.step s a cmd.2 t b
  code cmd := p.code cmd.1 cmd.2
  projects := by
    rintro s a ⟨d,c⟩ t b valid ⟨eq,edge⟩
    change d = a at eq
    cases eq
    exact p.projects valid edge

def Path (p : Model W D C) (s : W) (a : D) (xs : List C) (t : W) (b : D) :=
  ∃ inputs, inputs.map Prod.snd = xs ∧ Paired.Path (annotated p) s a inputs t b

variable {p : Model W D C} {s t : W} {a b : D} {xs ys : List C} {c : C}

theorem nil :
    Path p s a [] t b ↔ p.valid s a ∧ s = t ∧ a = b := by
  constructor
  · rintro ⟨_|⟨_,_⟩,eq,h⟩
    · exact h
    · cases eq
  · exact fun h => ⟨[],rfl,h⟩

theorem cons :
    Path p s a (c::xs) t b ↔ p.valid s a ∧ ∃ u d, p.step s a c u d ∧ Path p u d xs t b := by
  constructor
  · rintro ⟨_|⟨⟨k,x⟩,tail⟩,eq,h⟩
    · cases eq
    · obtain ⟨head,rest⟩ := List.cons.inj eq
      obtain ⟨valid,u,d,⟨_,edge⟩,more⟩ := h
      cases head
      exact ⟨valid,u,d,edge,tail,rest,more⟩
  · rintro ⟨valid,u,d,edge,tail,rfl,more⟩
    exact ⟨(a,c)::tail,rfl,valid,u,d,⟨rfl,edge⟩,more⟩

theorem replay (path : Path p s a xs t b) :
    ∃ inputs, inputs.map Prod.snd = xs ∧ Paired.Path (annotated p) s a inputs t b ∧
      VM.Trace expansion (VM.start (Series.compile (annotated p).code inputs) s)
        (VM.start (.done ()) t) := by
  obtain ⟨inputs,eq,h⟩ := path
  exact ⟨inputs,eq,h,Paired.trace h⟩

theorem append :
    Path p s a (xs ++ ys) t b ↔ ∃ u d, Path p s a xs u d ∧ Path p u d ys t b := by
  induction xs generalizing s a with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro right
      have valid : p.valid s a := by
        cases ys with
        | nil => exact (nil.mp right).1
        | cons => exact (cons.mp right).1
      exact ⟨s,a,nil.mpr ⟨valid,rfl,rfl⟩,right⟩
    · rintro ⟨u,d,left,right⟩
      obtain ⟨_,rfl,rfl⟩ := nil.mp left
      exact right
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨valid,u,d,edge,tail⟩
      obtain ⟨v,g,left,right⟩ := ih.mp tail
      exact ⟨v,g,cons.mpr ⟨valid,u,d,edge,left⟩,right⟩
    · rintro ⟨v,g,left,right⟩
      obtain ⟨valid,u,d,edge,tail⟩ := cons.mp left
      exact ⟨valid,u,d,edge,ih.mpr ⟨v,g,tail,right⟩⟩

end JsProof.Flow.Linear.Inputs
