import JModelAssignCallback

/-! Ordinary descriptor lookup can find an inherited setter. It is
called on the target, with the exact value of the preceding Get. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (methods callbacks store load_store)
open Flow.PropertyTransfer (Handler Handles assignment assignment_iff)
open TransferVM (Prefix History request)
open Objects.Assign (program)

def remember (l : Locals) (id : ObjectId) (v : V) : Locals :=
  {l with boxes := (id,v) :: l.boxes}

def ordinary : Handler Locals :=
  assignment fire (Objects.Assign.freshBox (fun _ => none) remember)

theorem handles : Handles methods ordinary :=
  assignment_iff dispatches (Objects.Assign.freshBox (fun _ => none) remember)

def SaveThenThrow (h : Realm) (i : ObjectId) (k : Key) (name : String) :=
  ∃ owner getter setter e c,
    Objects.search h i k h.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) e c⟩) ∧
    resolve setter h.extra.functions = some (.save name true) ∧ (h.load name).isSome = true

theorem setter {name} (found : SaveThenThrow h i k name) (v : V) :
    Runs machine (ordinary (.write i k v)) h (.throwValue (.object h.nodes.length))
      (error (store h name v)).2 := by
  obtain ⟨owner,g,s,e,c,hit,saved,declared⟩ := found
  rw [request handles]
  change Objects.set callbacks h i k v (.object i) h.nodes.length = _
  rw [Objects.set,hit]
  change some (Objects.Outcome.map (fun _ => true) (callbacks s (.object i) [v] h)) = _
  rw [invoked,saved,answer,ite_eq_left declared]
  rfl

theorem saved {target sources events name next}
    (past : Prefix ordinary u (program target sources) events h (.step (.write i k v) next))
    (found : SaveThenThrow h i k name) :
    ∃ t : Realm, History ordinary methods u target sources
      ⟨.throwValue (.object h.nodes.length),t,
        events ++ [.write i k v (.throwValue (.object h.nodes.length))]⟩ ∧
      t.load name = some v ∧ h.node h.nodes.length = none ∧
      t.node h.nodes.length = some {} ∧ t.extra.errors = h.nodes.length :: h.extra.errors := by
  refine ⟨(error (store h name v)).2,?_,load_store h name v,
    h.allocate_fresh {},h.node_allocate {},rfl⟩
  apply (TransferVM.history handles).mpr
  apply (Flow.PropertyTransfer.assign_iff handles).mp
  apply past.rejoin handles
  exact (TransferVM.continuation handles).mpr ⟨_,_,setter found v,rfl,rfl,rfl,rfl⟩

end JsProof.JSCert.Registered.AssignVM
