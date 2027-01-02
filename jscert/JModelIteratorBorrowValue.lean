import JModelIteratorBorrowCapture

/-!
Each loop iteration creates a new wrapper. Keep the actual final heap and the expected SameValue check in the trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBorrow
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V guarded)
open Iteration.Helper (Request)
open IteratorLive (Body)
open IteratorPass (Receiver Borrow)
open IteratorReplacement (Start Capture Access Perform)
variable {i : ObjectId} {h t : Memory} {self v : V} {q : Request} {b : Body}
  {fixed cls : Bool} {s : IteratorLive.State} {r : Receiver} {rs : List Receiver}
  {x : Borrow} {xs : List Borrow} {goal : Option Values.Datum}
  {items : List IteratorInputs.Atom} {vs : List V} {p : IteratorPass.Program}
open IteratorPass (captured expect passthrough Passed)
open IteratorReplacement (perform_iff perform_checked)

def IterationResult (fixed : Bool) (goal : Option Values.Datum) (v : V) (t : Memory) :=
  ∃ s, Create fixed false (captured v) s ∧
    Perform fixed s .next (.normal (expect v goal),t)

theorem unchanged (ok : IterationResult fixed goal v t) :
    expect v goal = v ∧ ∃ s, Create fixed false (captured v) s ∧ t = s.heap := by
  obtain ⟨s,made,called⟩ := ok
  obtain ⟨eq,heap⟩ := forwards made called
  exact ⟨eq,s,made,heap⟩

theorem return_iff : IterationResult true goal v t ↔ passthrough v goal = some t := by
  constructor
  · rintro ⟨s,made,called⟩
    rw [passthrough,make_iff.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [(perform_checked _).mp called]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [(Properties.same_iff _ _).mpr rfl]
    rfl
  · intro ok
    unfold passthrough at ok
    obtain ⟨s,made,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp more
    cases tag with
    | normal =>
      obtain ⟨_,tested,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      cases (Properties.same_iff _ _).mp (guarded tested)
      exact ⟨s,make_iff.mpr made,(perform_checked _).mpr ran⟩
    | _ => cases rest

def Entry (fixed : Bool) (goal : Option Values.Datum) (v : V) :=
  ∃ t, IterationResult fixed goal v t

theorem passed_iff : Passed v goal ↔ Entry false goal v := by
  constructor
  · rintro ⟨s,t,created,called⟩
    exact ⟨t,s,made_iff.mp created,perform_iff.mpr called⟩
  · rintro ⟨t,s,created,called⟩
    exact ⟨s,t,made_iff.mpr created,perform_iff.mp called⟩

theorem entry_iff : Entry true goal v ↔ (passthrough v goal).isSome = true := by
  constructor
  · rintro ⟨t,ok⟩
    rw [return_iff.mp ok]
    rfl
  · cases got : passthrough v goal with
    | none => intro bad; cases bad
    | some t => exact fun _ => ⟨t,return_iff.mpr got⟩

theorem ordinary_entry (ok : Entry true goal v) : Entry false goal v := by
  obtain ⟨t,s,created,called⟩ := ok
  exact ⟨t,s,project created,IteratorReplacement.performed called⟩

end JsProof.JSCert.Registered.IteratorBorrow
