import FlowMachine
import Test262ClassEvalExecute

/-!
Marker state for the class field eval profile. Both an immediate eval
and a later lexical closure invocation use machine requests. Every exit
returns the actual marker. Only a normal exit enters its continuation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FieldFlow
open Values Objects FieldEval
open Flow (Plan Runs)

inductive Request where
  | eval (site : Point)
  | invoke (callee : Product)

abbrev Code (p : Payload) := Plan Bool Request (Reply p Product)
abbrev Step (p : Payload) (α : Type) := Code p (Reply p α)
abbrev Operation (p : Payload) (α : Type) := Bool → Option (Reply p α)
abbrev System (p : Payload) := Flow.System Bool Request (Reply p Product)

variable {p : Payload} {α β : Type} {sys : System p}

def Realizes (sys : System p) (x : Step p α) (f : Operation p α) : Prop :=
  ∀ {b r t}, Runs sys x b r t ↔ f b = some r ∧ r.flag = t

def pure (v : α) : Step p α := .read fun b => .done (.normal v b)

def reject : Step p α := .read fun b => .done (.typeError b)

def next (x : Step p α) (k : α → Step p β) : Step p β :=
  x.bind fun
    | .normal v _ => k v
    | .typeError b => .done (.typeError b)
    | .syntaxError site why bad => .done (.syntaxError site why bad)

def mapped (x : Step p α) (f : α → β) : Step p β :=
  x.bind fun out => .done (out.map f)

theorem done_iff {r a : Reply p α} {t : Bool} :
    Runs sys (.done r) r.flag a t ↔ some r = some a ∧ a.flag = t := by
  rw [Runs.done_iff,Option.some.injEq]
  exact ⟨fun ⟨e,s⟩ => ⟨e,e ▸ s⟩,fun ⟨e,s⟩ => ⟨e,e.symm ▸ s⟩⟩

theorem realizes_pure (v : α) : Realizes sys (pure v) (fun b => some (.normal v b)) := by
  intro b r t
  rw [pure,Runs.read_iff]
  exact done_iff (r := .normal v b)

theorem realizes_reject : Realizes (α := α) sys reject (fun b => some (.typeError b)) := by
  intro b r t
  rw [reject,Runs.read_iff]
  exact done_iff (r := .typeError b)

variable {x : Step p α} {f : Operation p α}

theorem realizes_map (first : Realizes sys x f) (g : α → β) :
    Realizes sys (mapped x g) (fun b => do return (← f b).map g) := by
  intro b r t
  dsimp only
  rw [mapped,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,ran,tail⟩
    obtain ⟨step,rfl⟩ := first.mp ran
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail
    rw [step]
    cases out <;> exact ⟨rfl,rfl⟩
  · rintro ⟨result,same⟩
    obtain ⟨out,step,rest⟩ := splitBind result
    cases rest
    refine ⟨out,out.flag,first.mpr ⟨step,rfl⟩,?_⟩
    cases out <;> exact Runs.done_iff.mpr ⟨rfl,same⟩

theorem realizes_next {k : α → Step p β} {g : α → Operation p β}
    (first : Realizes sys x f) (rest : ∀ a, Realizes sys (k a) (g a)) :
    Realizes sys (next x k) (fun b => do let out ← f b; out.bind g) := by
  intro b r t
  dsimp only
  rw [next,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,ran,tail⟩
    obtain ⟨step,rfl⟩ := first.mp ran
    rw [step]
    cases out with
    | normal a => exact (rest a).mp tail
    | typeError b => exact (done_iff (r := .typeError b)).mp tail
    | syntaxError site why bad => exact (done_iff (r := .syntaxError site why bad)).mp tail
  · rintro ⟨result,same⟩
    obtain ⟨out,step,tail⟩ := splitBind result
    refine ⟨out,out.flag,first.mpr ⟨step,rfl⟩,?_⟩
    cases out with
    | normal a => exact (rest a).mpr ⟨tail,same⟩
    | typeError b => exact (done_iff (r := .typeError b)).mpr ⟨tail,same⟩
    | syntaxError site why bad => exact (done_iff (r := .syntaxError site why bad)).mpr ⟨tail,same⟩

theorem realizes_send {q : Request} {f : Operation p Product}
    (free : ∀ b, sys.permit q b) (run : Realizes sys (sys.expand q) f) :
    Realizes sys (.send q) f := by
  intro b r t
  rw [Runs.send_iff,and_iff_right (free b)]
  exact run

theorem realizes_trace {e : Flow.Expansion Bool Request (Reply p Product)}
    (ok : Realizes (Flow.plain e) x f) {b r t} :
    Flow.VM.Trace e (Flow.VM.start x b) (Flow.VM.start (.done r) t) ↔
      f b = some r ∧ r.flag = t :=
  Flow.VM.execution_iff.trans ok

end JsProof.Test262.Classes.FieldFlow
