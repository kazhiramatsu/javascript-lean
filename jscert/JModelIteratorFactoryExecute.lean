import JModelIteratorFactoryForward

/-!
Choose the direct, receiver binding or next-property factory path. Mismatched instructions have no run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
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
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
open Test262.IteratorBinding (Mode Test Executed home)
variable {mode : Mode} {q : Test} {qs : List Test} {ms : List Apply}
  {p : Test262.IteratorBinding.Program}
open Test262.IteratorBinding (factory error_is)
open GeneratorMeta (guarded)

theorem factory_iff :
    Run true s a short x ex z ↔ factory s a short x ex = some z := by
  constructor
  · rintro ⟨v,u,b,got,made,last⟩
    rw [factory,value_iff.mp got]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [bind_to_iff.mp made]
    cases ex with
    | none => cases last; rfl
    | some wanted =>
      obtain ⟨t,⟨called,clean,rfl⟩,rfl⟩ := last
      rw [relation,Flow.Linear.runs_iff,IteratorInputVM.forward_eq _ _ _ .undef] at called
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [called]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [observed clean]
      rfl
  · intro ok
    obtain ⟨⟨tag,u⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      obtain ⟨b,made,last⟩ := Assign.bind_some_iff.mp rest
      refine ⟨v,u,b,value_iff.mpr got,bind_to_iff.mpr made,?_⟩
      cases ex with
      | none => cases last; rfl
      | some wanted =>
        obtain ⟨⟨exit,t⟩,ran,tail⟩ := Assign.bind_some_iff.mp last
        obtain ⟨_,check,eq⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨yes,actual⟩ := Bool.and_eq_true_iff.mp (guarded check)
        obtain ⟨failed,clean⟩ := error_is yes
        cases failed
        cases eq
        exact ⟨t,⟨Flow.Linear.trace_iff.mpr
          ((IteratorInputVM.forward_eq _ _ _ .undef _).trans ran),clean,actual⟩,rfl⟩
    | _ => cases rest

def Edge (fixed : Bool) (a : Apply) (mode : Mode) (s : IteratorApply.Env) (q : Test)
    (z : IteratorApply.Env) :=
  match mode,q with
  | .direct,.direct x y wanted => Call fixed s a x y wanted z
  | .bindReceiver,.factory v want => Run fixed s a false v want z
  | .bindNext,.factory v want => Run fixed s a true v want z
  | _,_ => False

theorem edge_iff : Edge false a mode s q z ↔ Executed s a mode q z := by
  constructor
  · intro ok
    cases mode <;> cases q
    · exact .direct (call_iff.mp ok)
    · cases ok
    · cases ok
    · exact .receiver (run_iff.mp ok)
    · cases ok
    · exact .next (run_iff.mp ok)
  · intro ok
    cases ok with
    | direct h => exact call_iff.mpr h
    | receiver h => exact run_iff.mpr h
    | next h => exact run_iff.mpr h

theorem execute_iff :
    Edge true a mode s q z ↔ Test262.IteratorBinding.execute s a mode q = some z := by
  cases mode <;> cases q
  · exact direct_iff
  · constructor <;> intro h <;> cases h
  · constructor <;> intro h <;> cases h
  · exact factory_iff
  · constructor <;> intro h <;> cases h
  · exact factory_iff

theorem project (ok : Edge true a mode s q z) : Edge false a mode s q z := by
  cases mode <;> cases q
  · exact relaxed ok
  · cases ok
  · cases ok
  · exact projected ok
  · cases ok
  · exact projected ok

end JsProof.JSCert.Registered.IteratorFactories
