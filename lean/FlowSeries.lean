import FlowEffect

/-!
Compose a command list with a shared store and no intermediate return
value. The command implementation can be a request or a compound plan.
Splitting and joining executions preserves the entire boundary store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Series

variable {W Q R C : Type} {sys : System W Q R} {s t u : W}
  {step : C → Plan W Q R Unit} {xs ys : List C}

def compile (step : C → Plan W Q R Unit) : List C → Plan W Q R Unit
  | [] => .done ()
  | x::xs => (step x).bind fun _ => compile step xs

theorem empty : Runs sys (compile step []) s () t ↔ s = t := by
  rw [compile,Runs.done_iff,and_iff_right rfl]

theorem cons {x : C} :
    Runs sys (compile step (x::xs)) s () t ↔
      ∃ mid, Runs sys (step x) s () mid ∧ Runs sys (compile step xs) mid () t := by
  rw [compile,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,a,b⟩ => ⟨_,a,b⟩,fun ⟨_,a,b⟩ => ⟨(),_,a,b⟩⟩

theorem append :
    Runs sys (compile step (xs ++ ys)) s () t ↔
      ∃ mid, Runs sys (compile step xs) s () mid ∧ Runs sys (compile step ys) mid () t := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro all; exact ⟨_,empty.mpr rfl,all⟩
    · rintro ⟨_,start,tail⟩; cases empty.mp start; exact tail
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨_,two,three⟩ := ih.mp tail
      exact ⟨_,cons.mpr ⟨_,one,two⟩,three⟩
    · rintro ⟨_,start,three⟩
      obtain ⟨_,one,two⟩ := cons.mp start
      exact ⟨_,one,ih.mpr ⟨_,two,three⟩⟩

theorem trace_append {e : Expansion W Q R} :
    VM.Trace e (VM.start (compile step (xs ++ ys)) s) (VM.start (.done ()) t) ↔
      ∃ mid, VM.Trace e (VM.start (compile step xs) s) (VM.start (.done ()) mid) ∧
        VM.Trace e (VM.start (compile step ys) mid) (VM.start (.done ()) t) := by
  rw [VM.execution_iff,append]
  constructor
  · rintro ⟨_,a,b⟩; exact ⟨_,VM.execution_iff.mpr a,VM.execution_iff.mpr b⟩
  · rintro ⟨_,a,b⟩; exact ⟨_,VM.execution_iff.mp a,VM.execution_iff.mp b⟩

theorem execute {run : W → C → Option W}
    (one : ∀ {c s t}, Runs sys (step c) s () t ↔ run s c = some t) :
    Runs sys (compile step xs) s () t ↔ xs.foldlM run s = some t := by
  induction xs generalizing s with
  | nil => rw [empty,List.foldlM_nil]; exact Option.some.injEq _ _ |>.symm.to_iff
  | cons x xs ih =>
    rw [cons,List.foldlM_cons]
    constructor
    · rintro ⟨_,head,tail⟩
      rw [one.mp head]; exact ih.mp tail
    · intro ok
      cases hit : run s x with
      | none => rw [hit] at ok; cases ok
      | some mid =>
        rw [hit] at ok
        exact ⟨_,one.mpr hit,ih.mpr ok⟩

end JsProof.Flow.Series
