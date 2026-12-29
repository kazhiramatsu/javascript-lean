import Test262ArraySparseProxyDispatch

/-!
The compareArray assertion reads the completed journal first. Later
SameValue assertions read the ordinary target after all mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)

def check (p : Program) : Option Memory := do
  guard (decide (p.setup.method = .flip))
  let n ← p.setup.size.resolve
  let t ← ArraySparseExit.passed edit (p.initial n) proxy .flip []
  guard (decide (t.extra.log.reverse = p.messages))
  guard (p.assertions.all (ArraySparseExit.Probe.check t))
  return t

def verify (p : Program) := (check p).isSome

def Passed (p : Program) : Prop :=
  p.setup.method = .flip ∧ ∃ n t, p.setup.size.Yields n ∧
    ArraySparseExit.Performed edit (p.initial n) proxy .flip [] t ∧
    t.extra.log.reverse = p.messages ∧
    ∀ a ∈ p.assertions, ArraySparseExit.Observed t a

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases done : check p with
  | none => rw [verify,done] at ok;cases ok
  | some t =>
    obtain ⟨_,method,rest⟩ := unpack done
    obtain ⟨_,read,rest⟩ := unpack rest
    obtain ⟨u,run,rest⟩ := unpack rest
    obtain ⟨_,logs,rest⟩ := unpack rest
    obtain ⟨_,tests,_⟩ := unpack rest
    have yes := guarded tests
    rw [Values.checked_all] at yes
    exact ⟨of_decide_eq_true (guarded method),_,_,Size.yields read,
      ArraySparseExit.performed run,of_decide_eq_true (guarded logs),
      fun a member => ArraySparseExit.observed (yes a member)⟩

end JsProof.Test262.ArraySparseProxy
