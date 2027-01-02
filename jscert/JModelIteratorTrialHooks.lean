import JModelIteratorTrialWrite

/-!
Getters on next results may throw, and an echo with no arguments may return undefined. Neither behavior can supply an expected method or constructor identity while preserving the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrial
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
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorLazy (Source Trial Failure)
open IteratorClassFields (Plain static_iff field_iff)
open IteratorPlan (Apply)
open IteratorProxyValue (customId)
variable {field : Field} {code : Failure} {source : Source} {q : Trial} {a : Apply}
  {items : List Apply} {u z : Memory}
theorem thrown (hit : IteratorProxyValue.raise h = (.normal v,t)) : False := by
  rw [IteratorProxyValue.raise] at hit
  split at hit <;> cases hit

theorem abrupt {name : Key} (hit : IteratorLazy.abrupt h name = (.normal v,h)) : False := by
  have longer : h.nodes.length ≤ (h.allocate IteratorShape.ordinaryFunction).2.nodes.length := by
    change h.nodes.length ≤ (h.nodes ++ [IteratorShape.ordinaryFunction]).length
    rw [List.length_append]
    exact Nat.le_add_right _ _
  exact Nat.lt_irrefl _ (IteratorClassFields.allocated (o:={prototype := some root,properties := [(name,IteratorLazy.getter (h.allocate IteratorShape.ordinaryFunction).1)]})
    longer hit)

theorem next (hit : IteratorLazy.advance h [] code = (.normal v,h)) : v = .undef := by
  cases code with
  | call => exact False.elim (thrown hit)
  | done => exact False.elim (abrupt (name:=Keyed.Constructor.doneKey) hit)
  | value => exact False.elim (abrupt (name:=Keyed.Constructor.valueKey) hit)
  | echo => cases hit; rfl

theorem plain (i : ObjectId) (code : Failure) (f : Field) :
    Plain (IteratorLazy.context i code f).hooks.call := by
  intro fn id v h hit
  change IteratorLazy.invoke i code f fn (.object id) [] h = _ at hit
  dsimp only [IteratorLazy.invoke] at hit
  split at hit
  · exact next hit
  split at hit
  · cases hit
  split at hit
  · exact False.elim (Nat.lt_irrefl _ (returned hit))
  split at hit
  · exact False.elim (thrown hit)
  · cases hit

theorem error {custom : Bool} (safe : Plain call) :
    IteratorLazy.checkError custom (result,t) = true ↔
      IteratorLazy.ErrorIs call custom (result,t) := by
  refine ⟨fun hit => IteratorLazy.error_is hit call,?_⟩
  cases result with
  | normal => exact False.elim
  | typeError => intro hit; rw [IteratorLazy.checkError,Bool.not_eq_true']; exact hit
  | throwValue x =>
    cases x with
    | object id =>
      rintro ⟨yes,get⟩
      exact Bool.and_eq_true_iff.mpr ⟨yes,decide_eq_true ((static_iff (call:=call)
        (v:=.object customId) safe (by intro eq; cases eq)).mpr (IteratorApply.read_iff.mpr get))⟩
    | _ => exact False.elim

end JsProof.JSCert.Registered.IteratorTrial
