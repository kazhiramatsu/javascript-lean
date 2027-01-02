import JModelIteratorBorrowRequest

/-!
A successful passthrough next call must use the only registered method. Its unmodified captured value and the unchanged wrapper heap follow from that call.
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
open IteratorPass (captured)
open IteratorLive (hooks)
open IteratorReplacement (methods_iff next_uses invocation)

theorem singleton (made : Create fixed false b s) :
    ∃ fn, s.table = [(fn,b)] := by
  obtain ⟨st,init,_,_,_,eq⟩ := made
  rw [eq]
  change ∃ h, _ ∧ Ends _ h st.table st.heap at init
  obtain ⟨h,_,meth⟩ := init
  obtain ⟨⟨u,table⟩,entry,rest⟩ := Assign.bind_some_iff.mp (methods_iff.mp meth)
  obtain ⟨obj,_,done⟩ := Assign.bind_some_iff.mp entry
  cases done
  exact ⟨_,congrArg Prod.snd (Option.some.inj rest).symm⟩

theorem lookup {fn : ObjectId} (made : Create fixed false b s)
    (live : (s.table.lookup fn).isSome = true) : s.table.lookup fn = some b := by
  obtain ⟨g,eq⟩ := singleton made
  rw [eq,List.lookup_cons] at live ⊢
  cases test : (fn == g) <;> rw [test] at live <;> first | rfl | cases live

theorem trace {value : V} (made : Create fixed false b s)
    (ok : Perform fixed s .next (.normal value,t)) :
    ∃ owner, Ends (IteratorReplacement.invoke s.receiver b (.object owner) [])
      s.heap (.normal value) t := by
  have someSlot := made.elim fun _ a => a.2.2.1
  cases slot : s.handle.slot with
  | none => rw [slot] at someSlot; cases someSlot
  | some record =>
    have called := IteratorReplacement.next slot ok
    cases shape : record.method with
    | object fn =>
      rw [shape,Keyed.Constructor.call] at called
      by_cases hit : (hooks s.receiver s.table).callable s.heap fn = true
      · exact ⟨record.iterator,next_uses slot shape (lookup made hit) ok⟩
      · rw [ite_eq_right hit] at called
        cases called
    | _ => rw [shape] at called; cases called

theorem forwards {value : V} (made : Create fixed false (captured v) s)
    (ok : Perform fixed s .next (.normal value,t)) :
    value = v ∧ t = s.heap := by
  obtain ⟨owner,ran⟩ := trace made ok
  obtain ⟨_,_,u,first,second⟩ := invocation.mp ran
  cases relation.mp first
  cases relation.mp second
  exact ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.IteratorBorrow
