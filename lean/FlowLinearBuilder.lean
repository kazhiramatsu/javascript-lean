import FlowLinear

/-!
Compile a stateful source language whose transitions may also carry
proofs or other private data. Its projection must respect return and
bind. Each fragment names the actual source term in its type and
supplies the VM code and its equality for every initial state.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Builder

variable {W : Type} {M : Type → Type} [Monad M] {A B : Type}

structure Model (M : Type → Type) [Monad M] (W : Type) where
  run : {A : Type} → M A → Effect.Step W A
  done : ∀ {A : Type} (a : A) (s : W), run (pure a) s = some (a,s)
  next : ∀ {A B : Type} (x : M A) (k : A → M B) (s : W),
    run (x >>= k) s = (run x s >>= fun r => run (k r.1) r.2)

structure Fragment (m : Model M W) (term : M A) where
  code : Code W A
  runs : ∀ s, effect code s = m.run term s

variable {m : Model M W} {term : M A} {k : A → M B}

def value (a : A) : Fragment m (pure a) :=
  ⟨.done a,fun s => (m.done a s).symm⟩

def seq (first : Fragment m term) (rest : ∀ a, Fragment m (k a)) :
    Fragment m (term >>= k) where
  code := first.code.bind fun a => (rest a).code
  runs s := by
    rw [sequence,first.runs,m.next]
    cases m.run term s with
    | none => rfl
    | some pair => exact (rest pair.1).runs pair.2

theorem Fragment.trace (f : Fragment m term) {s t : W} {a : A} :
    VM.Trace expansion (VM.start f.code s) (VM.start (.done a) t) ↔ m.run term s = some (a,t) := by
  rw [trace_iff,f.runs]

theorem split (first : Fragment m term) (rest : ∀ a, Fragment m (k a))
    {s t : W} {b : B} :
    VM.Trace expansion (VM.start (seq first rest).code s) (VM.start (.done b) t) ↔
      ∃ a u, VM.Trace expansion (VM.start first.code s) (VM.start (.done a) u) ∧
        VM.Trace expansion (VM.start (rest a).code u) (VM.start (.done b) t) := by
  rw [VM.execution_iff,seq,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,h,j⟩; exact ⟨a,u,VM.execution_iff.mpr h,VM.execution_iff.mpr j⟩
  · rintro ⟨a,u,h,j⟩; exact ⟨a,u,VM.execution_iff.mp h,VM.execution_iff.mp j⟩

end JsProof.Flow.Linear.Builder
