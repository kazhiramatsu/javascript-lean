import FlowLinear

/-!
An operation can fall through, produce an explicit result, or block.
Only fall-through runs the suffix. This distinction matters even when
a callback's explicit result equals its default return value.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.ShortSeries

variable {W Q R C A : Type} {sys : System W Q R} {s t : W}
  {op : C → Plan W Q R (Option A)} {xs ys : List C} {v : Option A}

def compile (op : C → Plan W Q R (Option A)) : List C → Plan W Q R (Option A)
  | [] => .done none
  | x :: rest => (op x).bind fun
    | some a => .done (some a)
    | none => compile op rest

def finish (op : C → Plan W Q R (Option A)) (d : A) (xs : List C) : Plan W Q R A :=
  (compile op xs).bind fun result => .done (result.getD d)

theorem empty : Runs sys (compile op []) s v t ↔ v = none ∧ s = t := by
  rw [compile,Runs.done_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b⟩,fun ⟨a,b⟩ => ⟨a.symm,b⟩⟩

theorem cons {x : C} : Runs sys (compile op (x :: xs)) s v t ↔
    (∃ a, v = some a ∧ Runs sys (op x) s (some a) t) ∨
    ∃ u, Runs sys (op x) s none u ∧ Runs sys (compile op xs) u v t := by
  rw [compile,Runs.bind_iff]
  constructor
  · rintro ⟨_|a,u,one,rest⟩
    · exact .inr ⟨u,one,rest⟩
    · cases rest; exact .inl ⟨a,rfl,one⟩
  · rintro (⟨a,rfl,early⟩|⟨u,h,k⟩)
    · exact ⟨some a,t,early,.done⟩
    · exact ⟨none,u,h,k⟩

theorem append : Runs sys (compile op (xs ++ ys)) s v t ↔
    (∃ a, v = some a ∧ Runs sys (compile op xs) s (some a) t) ∨
    ∃ u, Runs sys (compile op xs) s none u ∧ Runs sys (compile op ys) u v t := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h; exact .inr ⟨s,.done,h⟩
    · rintro (⟨a,_,bad⟩|⟨u,h,k⟩)
      · cases (empty.mp bad).1
      · cases (empty.mp h).2; exact k
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro (⟨a,e,hit⟩|⟨u,one,rest⟩)
      · exact .inl ⟨a,e,cons.mpr (.inl ⟨a,rfl,hit⟩)⟩
      rcases ih.mp rest with ⟨a,e,hit⟩|⟨w,two,three⟩
      · exact .inl ⟨a,e,cons.mpr (.inr ⟨u,one,hit⟩)⟩
      · exact .inr ⟨w,cons.mpr (.inr ⟨u,one,two⟩),three⟩
    · rintro (⟨a,e,hit⟩|⟨w,head,last⟩)
      · rcases cons.mp hit with ⟨b,h,early⟩|⟨u,one,two⟩
        · exact .inl ⟨b,e.trans h,early⟩
        · exact .inr ⟨u,one,ih.mpr (.inl ⟨a,e,two⟩)⟩
      · rcases cons.mp head with ⟨_,h,_⟩|⟨u,one,two⟩
        · cases h
        · exact .inr ⟨u,one,ih.mpr (.inr ⟨w,two,last⟩)⟩

theorem trace_append {e : Expansion W Q R} :
    VM.Trace e (VM.start (compile op (xs ++ ys)) s) (VM.start (.done v) t) ↔
    (∃ a, v = some a ∧ VM.Trace e (VM.start (compile op xs) s) (VM.start (.done (some a)) t)) ∨
    ∃ u, VM.Trace e (VM.start (compile op xs) s) (VM.start (.done none) u) ∧
      VM.Trace e (VM.start (compile op ys) u) (VM.start (.done v) t) := by
  rw [VM.execution_iff,append]
  constructor
  · rintro (⟨a,e,h⟩|⟨u,h,k⟩)
    · exact .inl ⟨a,e,VM.execution_iff.mpr h⟩
    · exact .inr ⟨u,VM.execution_iff.mpr h,VM.execution_iff.mpr k⟩
  · rintro (⟨a,e,h⟩|⟨u,h,k⟩)
    · exact .inl ⟨a,e,VM.execution_iff.mp h⟩
    · exact .inr ⟨u,VM.execution_iff.mp h,VM.execution_iff.mp k⟩

theorem next (step : C → Linear.Code W (Option A)) (d : A) (x : C) (rest : List C) (start : W) :
    Linear.effect (finish step d (x :: rest)) start =
      (Linear.effect (step x) start >>= fun result =>
        match result.1 with
        | none => Linear.effect (finish step d rest) result.2
        | some a => some (a,result.2)) := by
  rw [finish,compile,Linear.sequence,Linear.sequence]
  cases Linear.effect (step x) start with
  | none => rfl
  | some pair =>
    obtain ⟨_|a,u⟩ := pair
    · exact (Linear.sequence (compile step rest) (fun a => .done (a.getD d)) u).symm
    · rfl

end JsProof.Flow.ShortSeries
