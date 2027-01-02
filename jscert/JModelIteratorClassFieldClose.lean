import JModelIteratorClassFieldRead

/-!
The eager closure hooks can signal an error, mutate the closed field or allocate a step object. A getter returning a non-undefined target without changes is impossible for these hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClassFields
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
theorem allocated {u : Memory} {o : Objects.Object} (larger : h.nodes.length ≤ t.nodes.length)
    (hit : IteratorTrace.allocate t o = (.normal v,u)) :
    h.nodes.length < u.nodes.length := by
  cases hit
  change h.nodes.length < (t.nodes ++ [o]).length
  rw [List.length_append]
  exact Nat.lt_succ_of_le larger

theorem not_same {o : Objects.Object}
    (hit : IteratorTrace.allocate h o = (.normal v,h)) : False :=
  Nat.lt_irrefl _ (allocated (Nat.le_refl _) hit)

theorem raised {label : String} (hit : IteratorTrace.raise h label = (.normal v,h)) : False := by
  unfold IteratorTrace.raise at hit
  split at hit
  · split at hit <;> cases hit
  · cases hit

theorem next_value {code : IteratorClosure.Next}
    (hit : IteratorClosure.advance h i code = (.normal v,h)) : False := by
  cases code with
  | throws => exact raised (label:="Error") hit
  | step _ =>
    unfold IteratorClosure.advance at hit
    cases eq : IteratorClosure.readClosed h i with
    | none => rw [eq] at hit; cases hit
    | some _ => rw [eq] at hit; exact not_same hit

theorem returned (hit : IteratorClosure.finish h i f = (.normal v,h)) : v = .undef := by
  cases f with
  | none => cases hit
  | some f =>
    rw [IteratorClosure.finish] at hit
    cases write : IteratorClosure.write h i f.write with
    | none => rw [write] at hit; cases hit
    | some out =>
      obtain ⟨reply,t⟩ := out
      rw [write] at hit
      cases reply with
      | normal b => cases b <;> cases hit; rfl
      | _ => cases hit

theorem eager (i : ObjectId) (next : IteratorClosure.Next)
    (fn : IteratorClosure.FunctionArg) (f : Option Field) :
    Plain (IteratorClosure.context i next fn f).hooks.call := by
  intro id target v h hit
  change IteratorClosure.invoke i next fn f id (.object target) [] h = _ at hit
  unfold IteratorClosure.invoke at hit
  split at hit
  · cases fn with
    | throws => exact False.elim (raised (label:="Error") hit)
    | _ => cases hit
  split at hit
  · split at hit
    · exact False.elim (next_value hit)
    split at hit
    · exact returned hit
    · cases hit
  · cases hit

end JsProof.JSCert.Registered.IteratorClassFields
