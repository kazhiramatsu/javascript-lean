import FlowEffect

/-! A list of statements with an explicit local environment in addition
    to the heap. Each VM cut carries both states to the next statement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Thread

variable {W Q R B C : Type} {sys : System W Q R} {s t : W} {b z : B}
  {step : B → C → Plan W Q R B} {x : C} {xs ys : List C}

def compile (step : B → C → Plan W Q R B) (b : B) : List C → Plan W Q R B
  | [] => .done b
  | x :: xs => (step b x).bind fun localState => compile step localState xs

theorem cons :
    Runs sys (compile step b (x :: xs)) s z t ↔
      ∃ c h, Runs sys (step b x) s c h ∧ Runs sys (compile step c xs) h z t :=
  Runs.bind_iff

theorem append :
    Runs sys (compile step b (xs ++ ys)) s z t ↔
      ∃ c h, Runs sys (compile step b xs) s c h ∧ Runs sys (compile step c ys) h z t := by
  induction xs generalizing b s with
  | nil =>
    constructor
    · exact fun ran => ⟨_,_,.done,ran⟩
    · rintro ⟨_,_,first,last⟩
      cases first
      exact last
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨_,_,first,rest⟩
      obtain ⟨_,_,more,last⟩ := ih.mp rest
      exact ⟨_,_,cons.mpr ⟨_,_,first,more⟩,last⟩
    · rintro ⟨_,_,left,right⟩
      obtain ⟨_,_,first,rest⟩ := cons.mp left
      exact ⟨_,_,first,ih.mpr ⟨_,_,rest,right⟩⟩

theorem trace_append {e : Expansion W Q R} :
    VM.Trace e (VM.start (compile step b (xs ++ ys)) s) (VM.start (.done z) t) ↔
      ∃ c h, VM.Trace e (VM.start (compile step b xs) s) (VM.start (.done c) h) ∧
        VM.Trace e (VM.start (compile step c ys) h) (VM.start (.done z) t) := by
  constructor
  · intro run
    obtain ⟨_,_,left,right⟩ := append.mp (VM.execution_iff.mp run)
    exact ⟨_,_,VM.execution_iff.mpr left,VM.execution_iff.mpr right⟩
  · rintro ⟨_,_,left,right⟩
    exact VM.execution_iff.mpr (append.mpr
      ⟨_,_,VM.execution_iff.mp left,VM.execution_iff.mp right⟩)

end JsProof.Flow.Thread
