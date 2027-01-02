import JModelJSONReadRun

/-!
Sequence per-call transitions without losing the heap boundary hidden
by the original predicates. Each client supplies its own operation,
including any private callback state that it resets at a new call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSeries
variable {S A : Type}

inductive Trace (act : A → S → S → Prop) : S → List A → S → Prop where
  | done : Trace act s [] s
  | step (now : act x s t) (tail : Trace act t xs u) : Trace act s (x::xs) u

variable {s u : S} {a : A} {xs ys : List A} {act next : A → S → S → Prop}

theorem head : Trace act s (a::xs) u ↔ ∃ t, act a s t ∧ Trace act t xs u := by
  constructor
  · intro h; cases h with | step first rest => exact ⟨_,first,rest⟩
  · rintro ⟨_,first,rest⟩; exact .step first rest

theorem append :
    Trace act s (xs ++ ys) u ↔ ∃ t, Trace act s xs t ∧ Trace act t ys u := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; exact ⟨_,.done,h⟩
    · rintro ⟨_,h,rest⟩; cases h; exact rest
  | cons x xs ih =>
    rw [List.cons_append,head]
    constructor
    · rintro ⟨_,first,rest⟩
      obtain ⟨_,mid,tail⟩ := ih.mp rest
      exact ⟨_,.step first mid,tail⟩
    · rintro ⟨_,start,endStep⟩
      obtain ⟨_,first,rest⟩ := head.mp start
      exact ⟨_,first,ih.mpr ⟨_,rest,endStep⟩⟩

def Covered (act : A → S → S → Prop) (s : S) (xs : List A) :=
  ∃ t, Trace act s xs t

theorem covered : Covered act s (a::xs) ↔ ∃ t, act a s t ∧ Covered act t xs := by
  constructor
  · rintro ⟨_,whole⟩
    obtain ⟨_,first,last⟩ := head.mp whole
    exact ⟨_,first,_,last⟩
  · rintro ⟨_,first,_,last⟩
    exact ⟨_,.step first last⟩

theorem bridge {program : S → List A → Prop}
    (single : ∀ {x i j}, act x i j ↔ next x i j)
    (empty : ∀ h, program h [])
    (step : ∀ {h t x more}, next x h t → program t more → program h (x::more))
    (split : ∀ {h x more}, program h (x::more) → ∃ t, next x h t ∧ program t more) :
    Covered act s xs ↔ program s xs := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ => empty _,fun _ => ⟨_,.done⟩⟩
  | cons x xs ih =>
    rw [covered]
    constructor
    · rintro ⟨_,one,rest⟩; exact step (single.mp one) (ih.mp rest)
    · intro h
      obtain ⟨_,one,rest⟩ := split h
      exact ⟨_,single.mpr one,ih.mpr rest⟩

end JsProof.JSCert.Registered.JSONSeries
