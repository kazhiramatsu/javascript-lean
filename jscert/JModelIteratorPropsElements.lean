import JModelIteratorPropsDiscover
import FlowLinearObserve

/-!
Allocate each source element in order, retain its fresh identity and write it to the allocated array before evaluating the next element. Each subsequent identity call observes the exact value read back.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorProps (Leaf thisIdentity)

def elements (i : ObjectId) (n : Nat) : List Leaf → Code Memory (List V)
  | [] => .done []
  | x :: xs =>
    (emit fun h => IteratorProps.leaf h n x).bind fun item =>
      (Flow.Linear.update fun t => Iteration.Collect.put t i n item).bind fun _ =>
        (elements i (n+1) xs).bind fun more => .done (item :: more)

theorem elements_eq (i : ObjectId) (n : Nat) (xs : List Leaf) (s : Memory) :
    effect (elements i n xs) s = IteratorProps.elements i s n xs := by
  induction xs generalizing s n with
  | nil => rfl
  | cons x xs ih =>
    rw [elements,Flow.Linear.sequence,emit_effect,IteratorProps.elements]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,update_eq]
    cases Iteration.Collect.put (IteratorProps.leaf s n x).2 i n (IteratorProps.leaf s n x).1 with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,ih]
      cases IteratorProps.elements i t (n+1) xs <;> rfl

theorem count {i : ObjectId} {n : Nat} {xs : List Leaf} {vs : List V} {s t : Memory}
    (ok : Ends (elements i n xs) s vs t) : vs.length = xs.length := by
  rw [relation,Flow.Linear.runs_iff,elements_eq] at ok
  exact IteratorProps.element_count ok

def returnsSelf (x : V) (h : Memory) := decide ((thisIdentity h x).1 = .normal x)

def visit (xs : List V) := Flow.Linear.observe (xs.map returnsSelf) (.done ())

theorem every (xs : List V) (h : Memory) :
    (xs.map returnsSelf).all (· h) = IteratorProps.visit h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.all_cons,ih]
    rfl

theorem visited {xs : List V} {h t : Memory} :
    Ends (visit xs) h () t ↔ IteratorProps.visit h xs = true ∧ h = t := by
  rw [visit,relation,Flow.Linear.observe_iff,every,Flow.Runs.done_iff]
  exact and_congr Iff.rfl ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem visit_eq (xs : List V) (h : Memory) :
    result (visit xs) h = guard (IteratorProps.visit h xs) := by
  rw [result,visit,Flow.Linear.observe_eq,every,IteratorProps.every_value]
  rfl

theorem visit_prefix (xs ys : List V) (h : Memory) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (visit (xs ++ ys)) h)
      (Flow.VM.start (visit ys) h) := by
  rw [visit,List.map_append]
  exact Flow.Linear.observe_prefix ((every xs h).trans (IteratorProps.every_value _ _)) _ _

end JsProof.JSCert.Registered.IteratorClients
