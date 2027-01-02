import JModelIteratorBorrowReceiver

/-!
Borrowed methods reject over the post-allocation heap. The failed invocation preserves that heap including any receiver allocation.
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
open IteratorPass (Denied AllDenied deny)
open IteratorLive (hooks)
open IteratorFrom (slot)

def Refused (q : Request) (s : IteratorLive.State) (r : Receiver) :=
  ∃ self t, Acquire s.heap r self t ∧ self ≠ .object s.handle.id ∧
    Ends (IteratorWrapper.invoke (hooks s.receiver s.table) root (slot s.handle self) q)
      t .typeError t

theorem absent (different : self ≠ .object s.handle.id) : slot s.handle self = none := by
  rw [slot,ite_eq_right different]

theorem wrong (got : Acquire s.heap r self t) (different : self ≠ .object s.handle.id) :
    Refused q s r := by
  refine ⟨self,t,got,different,?_⟩
  rw [absent different]
  exact IteratorWrapper.wrong_receiver _ _ _ _

theorem refused_iff : Refused q s r ↔ Denied s q r := by
  constructor
  · rintro ⟨self,t,got,ne,ran⟩
    exact ⟨self,t,acquire_iff.mp got,ne,absent ne,IteratorWrapper.invoke_iff.mp ran⟩
  · rintro ⟨self,t,got,ne,_,ran⟩
    exact ⟨self,t,acquire_iff.mpr got,ne,IteratorWrapper.invoke_iff.mpr ran⟩

theorem reject_iff : Refused q s r ↔ IteratorPass.reject s q r = true := by
  constructor
  · rintro ⟨self,t,got,ne,ran⟩
    have run : IteratorPass.attempt s q self t = some (.typeError,t) :=
      Iteration.From.apply_iff.mpr (IteratorWrapper.invoke_iff.mp ran)
    rw [IteratorPass.reject,acquire_iff.mp got]
    dsimp only
    rw [ite_eq_right ne,run]
    rfl
  · intro ok
    cases got : IteratorPass.receive s.heap r with
    | none => rw [IteratorPass.reject,got] at ok; cases ok
    | some pair =>
      obtain ⟨self,t⟩ := pair
      apply wrong (acquire_iff.mpr got)
      intro eq
      rw [IteratorPass.reject,got] at ok
      dsimp only at ok
      rw [ite_eq_left eq] at ok
      cases ok

theorem denied_iff : AllDenied s q rs ↔ Series.Inspect (Refused q) s rs := by
  induction rs with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons r rs ih =>
    rw [Series.inspect_cons,refused_iff,← ih]
    exact ⟨fun | .cons first rest => ⟨first,rest⟩, fun ⟨first,rest⟩ => .cons first rest⟩

theorem deny_iff : Series.Inspect (Refused q) s rs ↔ deny s q rs = true :=
  IteratorSchedule.all (one := IteratorPass.reject s q) reject_iff rfl (fun _ _ => rfl)

end JsProof.JSCert.Registered.IteratorBorrow
