import JModelAssignArrayIndex

/-! A RangeError in this transfer must originate at a numeric length
request. It has a fresh identity on the exact heap where it was
thrown and leaves the previously updated target in place. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}

open Objects.Arrays (lengthOf asLength)
open TransferVM (Prefix)
open Objects.Assign (Event)
variable {xs ys : List Event} {target : ObjectId} {out : Objects.Completion V}
  {sources : List V} {err : V}

def InvalidLength (h : Realm) (i : ObjectId) (k : Key) (v err : V) (t : Realm) :=
  ∃ o n x, k = lengthKey ∧ h.node i = some o ∧ o.prototype = none ∧
    lengthOf o = some (n,true) ∧ v = .primitive (.number x) ∧ asLength x = none ∧
    err = .object h.nodes.length ∧ h.node h.nodes.length = none ∧
    t.node h.nodes.length = some {} ∧ t.extra.errors = h.nodes.length :: h.extra.errors ∧
    t.node i = some o

theorem invalid_length (mark : isArray h i = true)
    (hit : methods.write h i k v = some (.throwValue err,t)) :
    InvalidLength h i k v err t := by
  obtain ⟨o,n,w,node,proto,size,desc⟩ := shape mark hit
  rcases desc with ⟨len,input⟩|⟨_,_,eq⟩
  · rcases length_shape input with ⟨_,no,_⟩|⟨x,rfl,val,⟨bad,thrown,rfl⟩|⟨_,_,eq⟩⟩
    · cases no
    · cases thrown
      exact ⟨_,_,_,len,node,proto,size,val,bad,rfl,h.allocate_fresh {},h.node_allocate {},
        rfl,Heap.allocate_preserves node {}⟩
    · cases eq
  · cases eq

theorem range_fault (array : isArray h target = true)
    (run : Flow.PropertyTransfer.Execution port h (program (.object target) sources)
      ⟨out,t,xs ++ .write i k v (.throwValue err) :: ys⟩) :
    i = target ∧ out = .throwValue err ∧ ys = [] ∧
      ∃ live next, Frame target h live ∧
        Prefix port h (program (.object target) sources) xs live (.step (.write i k v) next) ∧
        InvalidLength live i k v err t := by
  obtain ⟨live,next,past,hit,raised,done⟩ := TransferVM.stopped handles run
  obtain ⟨before,rfl⟩ := at_write array past
  exact ⟨rfl,raised,done,_,_,before,past,
    invalid_length before.array ((TransferVM.request handles).mp hit)⟩

end JsProof.JSCert.Registered.ArrayTransfer
