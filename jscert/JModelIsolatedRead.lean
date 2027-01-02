import JModelImmutableMachine
import JModelModuleLogic
import FlowLinearIsolate

/-!
Pure control between isolated effects. Each isolated instruction returns
both its computed value and the state produced by its subtrace. The
ambient unit is reserved for sequencing, never for modeling the JS heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IsolatedRead
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
variable {A B S : Type}

abbrev Job (A : Type) := Code Unit A

def extract (x : Job A) := (effect x ()).map Prod.fst

def demand (x : Option A) : Job A := Flow.Linear.fetch x Flow.Plan.done

def sub (s : S) (p : Code S A) : Job (A × S) := Flow.Linear.isolate s p

theorem trace {p : Job A} {a : A} : Ends p () a () ↔ extract p = some a := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,extract]
  cases effect p () with
  | none => exact ⟨fun e => (nomatch e),fun e => nomatch e⟩
  | some pair =>
    obtain ⟨x,u⟩ := pair
    cases u
    exact ⟨fun eq => by cases eq; rfl,fun eq => by
      change some x = some a at eq
      cases eq
      rfl⟩

theorem box (s : S) (x : Code S A) : extract (sub s x) = effect x s := by
  rw [extract,sub,Flow.Linear.isolate_eq]
  cases effect x s <;> rfl

theorem asked (x : Option A) : extract (demand x) = x := by cases x <;> rfl

theorem finish (a : A) : extract (.done a) = some a := rfl

theorem link (x : Job A) (k : A → Job B) :
    extract (x.bind k) = (extract x >>= fun a => extract (k a)) := by
  rw [extract,Flow.Linear.sequence,extract]
  cases effect x () with
  | none => rfl
  | some pair =>
    obtain ⟨x,u⟩ := pair
    cases u
    rfl

theorem demand_link (x : Option A) (k : A → Job B) :
    extract ((demand x).bind k) = (x >>= fun a => extract (k a)) := by
  rw [link,asked]

theorem subtrace {s t : S} {p : Code S A} {x : A} :
    Ends (sub s p) () (x,t) () ↔ Ends p s x t :=
  trace.trans (by rw [box,AsyncMachine.relation,Flow.Linear.runs_iff])

end JsProof.JSCert.Registered.IsolatedRead
