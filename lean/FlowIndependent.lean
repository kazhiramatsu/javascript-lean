import FlowEffect

/-! Repeat a plan on a common initial store. First save the exact result
and final store of each invocation, then restore the starting state.
The certificate relates every saved pair to the input at the same index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Independent

variable {W Q R A X : Type}

def batch (base : W) (step : X → Plan W Q R A) :
    List X → Plan W Q R (List (A × W))
  | [] => .done []
  | x :: xs => (step x).bind fun a =>
    .read fun t => .write base ((batch base step xs).bind fun rest => .done ((a,t)::rest))

inductive Records (P : X → A → W → Prop) : List X → List (A × W) → Prop where
  | nil : Records P [] []
  | cons {x : X} {xs : List X} {a : A} {t : W} {reports : List (A × W)} :
    P x a t → Records P xs reports → Records P (x::xs) ((a,t)::reports)

def Trace (e : Expansion W Q R) (base : W) (step : X → Plan W Q R A)
    (P : X → A → W → Prop) (xs : List X) :=
  ∃ reports, VM.Trace e (VM.start (batch base step xs) base) (VM.start (.done reports) base) ∧
    Records P xs reports

variable {e : Expansion W Q R} {base : W} {step : X → Plan W Q R A}
  {P : X → A → W → Prop} {x : X} {xs ys : List X}

theorem cons_iff : Trace e base step P (x::xs) ↔
    (∃ a t, VM.Trace e (VM.start (step x) base) (VM.start (.done a) t) ∧ P x a t) ∧
    Trace e base step P xs := by
  constructor
  · rintro ⟨reports,whole,proof⟩
    rw [VM.execution_iff,batch,Runs.bind_iff] at whole
    obtain ⟨a,t,one,more⟩ := whole
    rw [Runs.read_iff,Runs.write_iff,Runs.bind_iff] at more
    obtain ⟨rest,z,later,last⟩ := more
    cases last
    cases proof with
    | cons head tail => exact ⟨⟨_,_,VM.execution_iff.mpr one,head⟩,
        ⟨_,VM.execution_iff.mpr later,tail⟩⟩
  · rintro ⟨⟨a,t,one,head⟩,reports,more,tail⟩
    refine ⟨_,?_,.cons head tail⟩
    rw [VM.execution_iff,batch,Runs.bind_iff]
    exact ⟨a,t,VM.execution_iff.mp one,.read (.write (Runs.bind_iff.mpr
      ⟨reports,base,VM.execution_iff.mp more,.done⟩))⟩

theorem trace_iff : Trace e base step P xs ↔
    ∀ x ∈ xs, ∃ a t, VM.Trace e (VM.start (step x) base) (VM.start (.done a) t) ∧ P x a t := by
  induction xs with
  | nil => exact ⟨fun _ _ no => (by cases no), fun _ => ⟨[],.refl,.nil⟩⟩
  | cons x xs ih =>
    rw [cons_iff,ih]
    constructor
    · intro both y mem
      rcases List.mem_cons.mp mem with rfl | seen
      · exact both.1
      · exact both.2 _ seen
    · exact fun each => ⟨each x (.head _),fun y seen => each y (.tail x seen)⟩

theorem append_iff : Trace e base step P (xs ++ ys) ↔
    Trace e base step P xs ∧ Trace e base step P ys := by
  rw [trace_iff,trace_iff,trace_iff]
  constructor
  · exact fun all => ⟨fun x h => all x (List.mem_append.mpr (.inl h)),
      fun y h => all y (List.mem_append.mpr (.inr h))⟩
  · rintro ⟨first,last⟩ x seen
    exact (List.mem_append.mp seen).elim (first x) (last x)

end JsProof.Flow.Independent
