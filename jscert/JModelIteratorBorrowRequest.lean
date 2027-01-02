import JModelIteratorBorrowBrand

/-!
Each method is read from its new wrapper before the independent bad-receiver calls. The checked reading uses a data descriptor.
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
open IteratorReplacement (start_iff capture_iff capture_checked)
open IteratorPass (Made Borrowed)
open IteratorObserved (data_iff property_iff)

def Create (fixed cls : Bool) (b : Body) (s : IteratorLive.State) :=
  ∃ st, Start ⟨cls,b,none⟩ st ∧ Capture fixed st s

theorem made_iff : Made cls b s ↔ Create false cls b s :=
  exists_congr fun _ => and_congr start_iff.symm capture_iff.symm

theorem make_iff : Create true cls b s ↔ IteratorPass.make cls b = some s :=
  (exists_congr fun _ => and_congr start_iff (capture_checked (.object IteratorPlan.iterCtor))).trans
    Assign.bind_some_iff.symm

theorem project (hit : Create true cls b s) : Create false cls b s := by
  obtain ⟨st,init,cap,rest⟩ := hit
  exact ⟨st,init,IteratorAdapters.project cap,rest⟩

def Group (fixed : Bool) (b : Body) (x : Borrow) :=
  ∃ s, Create fixed true b s ∧ Access fixed s x.method ∧
    Series.Inspect (Refused x.method) s x.receivers

theorem borrowed_iff : Borrowed b x ↔ Group false b x :=
  exists_congr fun _ => and_congr made_iff (and_congr property_iff.symm denied_iff)

theorem borrow_iff : Group true b x ↔ IteratorPass.borrow b x = true := by
  constructor
  · rintro ⟨s,created,key,group⟩
    rw [IteratorPass.borrow,make_iff.mp created]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (data_iff.mp key),deny_iff.mp group⟩
  · intro ok
    cases got : IteratorPass.make true b with
    | none => rw [IteratorPass.borrow,got] at ok; cases ok
    | some s =>
      rw [IteratorPass.borrow,got] at ok
      change (_ && IteratorPass.deny s x.method x.receivers) = true at ok
      obtain ⟨test,denied⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨s,make_iff.mpr got,data_iff.mpr (of_decide_eq_true test),deny_iff.mpr denied⟩

theorem ordinary (checked : Group true b x) : Group false b x := by
  obtain ⟨s,created,read,group⟩ := checked
  exact ⟨s,project created,IteratorObserved.weaken read,group⟩

end JsProof.JSCert.Registered.IteratorBorrow
