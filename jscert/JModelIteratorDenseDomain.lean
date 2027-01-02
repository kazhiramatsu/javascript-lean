import JModelIteratorDenseArguments
import Test262IteratorLazy

/-!
Array literal iteration preserves the input length. Therefore the executable fuel budget is sufficient even when the original enumeration witness did not mention a bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open Iteration.Indexed (plain Collected collect)
open IteratorPlan (Apply)
open IteratorPass (layout)
open IteratorTrace (arrayProto)
open Flow.Linear (isolate isolate_trace)
variable {u : Memory} {xs ys : List V} {actions : List Apply}
open IteratorInputs (Atom)
variable {items : List Atom} {inputs : Option (List Atom)} {shared : Bool}

theorem enumerate_checked :
    (∃ z, Ends (enumerate items) IteratorPass.empty xs z) ↔ IteratorPass.entries items = some xs := by
  rw [enumerate_iff]
  refine ⟨?_,IteratorPass.enumerated⟩
  rintro ⟨ys,u,o,i,h,t,read,lit,made,stepped⟩
  have node : h.node i = some o := by
    have found := u.heap.node_allocate o
    rw [made] at found
    exact found
  have ran := (executable lit node).mpr (walk_iff.mpr stepped)
  rw [IteratorPass.entries,read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [lit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [made]
  dsimp only
  rw [ran]
  rfl

def Domain (shared : Bool) : Option (List Atom) → Prop
  | none => True
  | some items => shared = false ∧ ∃ xs z, Ends (enumerate items) IteratorPass.empty xs z

theorem domain_iff :
    Domain shared inputs ↔ IteratorLazy.Domain shared inputs := by
  cases inputs with
  | none => rfl
  | some _ => exact and_congr Iff.rfl (exists_congr fun _ => enumerate_iff)

theorem domain_checked :
    Domain shared inputs ↔ IteratorLazy.domain shared inputs = true := by
  refine ⟨?_,fun ok => domain_iff.mpr (IteratorLazy.enumerated ok)⟩
  cases inputs with
  | none => exact fun _ => rfl
  | some items =>
    rintro ⟨rfl,xs,z,ran⟩
    rw [IteratorLazy.domain,enumerate_checked.mp ⟨z,ran⟩]
    rfl

end JsProof.JSCert.Registered.IteratorDense
