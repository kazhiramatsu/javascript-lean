import FlowSmallStepVisit

/-!
The source machine diverges exactly when every configuration reachable
from the start can take a step. A stuck configuration is a separate
finite witness, even if the source evaluator merges both cases into
the same missing answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.SmallStep

open Conditions
variable {S : Type} {model : SmallStep S} {s t u v : S} {i j n : Nat}

abbrev Stack (S : Type) := VM.Stack S Unit Unit Unit Unit
abbrev Config (S : Type) := VM.Config S Unit Unit Unit

theorem Path.prefix (path : model.Path s t n) (k : Stack S) :
    ∃ l : Stack S, VM.Trace model.machine.expand
      (.active (start S) s k) (.active (start S) t l) := by
  induction path generalizing k with
  | here => exact ⟨_,.refl⟩
  | @next s u t _ edge _ ih =>
    obtain ⟨l,tail⟩ := ih (.push .done k)
    have step : VM.Trace model.machine.expand
        (.active (model.next s) s (.push .done k)) (.active (start S) t l) := by
      rw [edge.step]
      exact .next rfl tail
    exact ⟨l,.next rfl (.next rfl step)⟩

def Stuck (model : SmallStep S) (t : S) :=
  model.final t = false ∧ model.advance t = none

theorem Path.unsupported (path : model.Path s t n) (stuck : model.Stuck t) :
    ∃ c : Config S, VM.Trace model.machine.expand (VM.start (start S) s) c ∧
      VM.step model.machine.expand c = .unsupported "no applicable transition" := by
  obtain ⟨k,trace⟩ := path.prefix .empty
  refine ⟨.active (model.next t) t (.push .done k),trace.trans (.next rfl (.next rfl .refl)),?_⟩
  rw [blocked stuck.1 stuck.2]
  rfl

inductive Active (model : SmallStep S) (s : S) : Config S → Prop where
  | enter {t : S} {n : Nat} {k : Stack S} :
      model.Path s t n → Active model s (.active (start S) t k)
  | fetch {t : S} {n : Nat} {k : Stack S} :
      model.Path s t n → Active model s (.active (.read model.next) t k)
  | write {t u : S} {n : Nat} {k : Stack S} : model.Path s t n → model.Edge t u →
      Active model s (.active (.write u (start S)) t k)

def Productive (model : SmallStep S) (s : S) :=
  ∀ t n, model.Path s t n → ∃ u, model.Edge t u

theorem spins_iff :
    VM.Spins model.machine.expand (VM.start (start S) s) ↔ model.Productive s := by
  constructor
  · intro infinite t n path
    cases final : model.final t with
    | true => exact False.elim (infinite.no_result (path.depth final).runs)
    | false =>
      cases h : model.advance t with
      | some u => exact ⟨u,final,h⟩
      | none =>
        obtain ⟨_,trace,stuck⟩ := path.unsupported ⟨final,h⟩
        exact False.elim (infinite.no_error trace _ stuck)
  · intro forever
    refine ⟨model.Active s,.enter .here,?_⟩
    intro c active
    cases active with
    | enter path => exact ⟨_,rfl,.fetch path⟩
    | @fetch t n k path =>
      obtain ⟨u,edge⟩ := forever t n path
      refine ⟨.active (model.next t) t k,rfl,?_⟩
      rw [edge.step]
      exact .write path edge
    | write path edge => exact ⟨_,rfl,.enter (path.append (.next edge .here))⟩

theorem Path.no_result (path : model.Path s t n) (stuck : model.Stuck t) :
    ¬ Runs model.machine (start S) s () u := by
  intro run
  induction path with
  | here =>
    have step := Runs.read_iff.mp (Runs.send_iff.mp run).2
    rw [blocked stuck.1 stuck.2] at step
    cases step
  | next edge _ ih =>
    have step := Runs.read_iff.mp (Runs.send_iff.mp run).2
    rw [edge.step] at step
    exact ih stuck (Runs.write_iff.mp step)

theorem trace_iff :
    VM.Trace model.machine.expand (VM.start (start S) s) (VM.start (.done ()) t) ↔
      (∃ n, model.Path s t n) ∧ model.final t = true :=
  VM.execution_iff.trans runs_iff

end JsProof.Flow.SmallStep
