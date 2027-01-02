import JModelIteratorClassFieldFile
import Test262IteratorLazy

/-!
An ordinary field write preserves the number of heap nodes. The supplied call dispatcher rejects a setter receiving a single argument with an object receiver. Every valid return result subsequently allocates a new object.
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
theorem data_length {name : Key} {out : Outcome Cell Bool}
    (wrote : WriteData h name v (.object i) out) : out.2.nodes.length = h.nodes.length := by
  cases wrote <;> first | rfl | exact List.length_set

theorem setter_stuck {fn : ObjectId} :
    IteratorTrace.call fn (.object i) [v] h = IteratorTrace.stuck h := by
  change IteratorTrace.forward (IteratorTrace.calls 9) fn (.object i) [v] h = _
  unfold IteratorTrace.forward
  cases (data h).methods.lookup fn with
  | none => rfl
  | some code => cases code <;> rfl

theorem write_length {name : Key} {out : Outcome Cell Bool} {d : Option Descriptor}
    (wrote : Write IteratorTrace.call h name v (.object i) d out) :
    out.2.nodes.length = h.nodes.length := by
  cases wrote with
  | absent field | data field => exact data_length field
  | readonly | missing => rfl
  | setter => rw [setter_stuck]; rfl

theorem field_length {name : Key} {fuel : Nat} {out : Outcome Cell Bool}
    (wrote : Objects.Set IteratorTrace.call h i name v (.object i) fuel out) :
    out.2.nodes.length = h.nodes.length := by
  obtain ⟨_,_,change⟩ := wrote
  exact write_length change

theorem returned {out : V}
    (hit : IteratorLazy.finish h i field = (.normal out,t)) : h.nodes.length < t.nodes.length := by
  rw [IteratorLazy.finish] at hit
  cases e : IteratorClosure.finish h i (some field) with
  | mk result u =>
    rw [e] at hit
    cases result with
    | normal v =>
      cases v with
      | primitive d =>
        cases d with
        | undef =>
          have len : u.nodes.length = h.nodes.length :=
            field_length (IteratorClosure.closed e)
          exact IteratorClassFields.allocated (Nat.le_of_eq len.symm) hit
        | _ => cases hit
      | _ => cases hit
    | _ => cases hit

end JsProof.JSCert.Registered.IteratorTrial
