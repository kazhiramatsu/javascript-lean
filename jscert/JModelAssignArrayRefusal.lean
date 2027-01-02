import JModelAssignArrayFrame

/-! A normal false at the length key has two explanations. A locked
length leaves the target untouched. An interrupted shrink retains all
earlier deletions and restores length to the blocking index plus one. -/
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

open TransferVM (Prefix)
open Objects.Assign (Event)
open Objects.Arrays (lengthOf asLength resize deletions eraseAll withLength)
variable {xs ys : List Event} {target : ObjectId} {out : Objects.Completion V} {sources : List V}

def Blocked (h : Realm) (i : ObjectId) (v : V) (t : Realm) :=
  ∃ o n w, h.node i = some o ∧ o.prototype = none ∧ lengthOf o = some (n,w) ∧
    ((w = false ∧ t = h) ∨
      ∃ x m after front q back d j, w = true ∧ v = .primitive (.number x) ∧
        asLength x = some m ∧ m < n ∧ resize o n m = (false,after) ∧
        deletions o m = front ++ q :: back ∧ q.arrayIndex = some j ∧ m ≤ j ∧
        (eraseAll (withLength o m true) front).own q = some d ∧ d.configurable = false ∧
        after = withLength (eraseAll (withLength o m true) front) (j+1) true ∧
        t = h.setNode i after ∧ t.node i = some after ∧ lengthOf after = some (j+1,true))

theorem blocked (mark : isArray h i = true)
    (hit : methods.write h i lengthKey v = some (.normal false,t)) : Blocked h i v t := by
  obtain ⟨o,n,w,node,proto,size,desc⟩ := shape mark hit
  refine ⟨_,_,_,node,proto,size,?_⟩
  rcases desc with ⟨_,len⟩|⟨ne,_⟩
  · rcases length_shape len with ⟨locked,_,same⟩|⟨x,yes,val,⟨_,no,_⟩|⟨m,num,eq⟩⟩
    · exact .inl ⟨locked,same⟩
    · cases no
    · cases cut : resize o n m with
      | mk ok after =>
        rw [cut] at eq
        cases eq
        obtain ⟨lt,front,q,back,d,j,order,idx,ge,own,rigid,restore,final⟩ :=
          Objects.Arrays.resize_blocked cut
        exact .inr ⟨_,_,_,_,_,_,_,_,yes,val,num,lt,cut,order,idx,ge,own,rigid,
          restore,rfl,Heap.node_setNode node _,final⟩
  · exact False.elim (ne rfl)

theorem shrink (array : isArray h target = true)
    (run : Flow.PropertyTransfer.Execution port h (program (.object target) sources)
      ⟨out,t,xs ++ .write i lengthKey v (.normal false) :: ys⟩) :
    i = target ∧ out = .typeError ∧ ys = [] ∧
      ∃ live next, Frame target h live ∧ Frame target h t ∧
        Prefix port h (program (.object target) sources) xs live (.step (.write i lengthKey v) next) ∧
        Blocked live i v t := by
  obtain ⟨u,next,past,hit,_,raised,stopped⟩ := TransferVM.refused handles run
  obtain ⟨before,rfl⟩ := at_write array past
  have after := one before.array (req := .write i lengthKey v) rfl hit
  exact ⟨rfl,raised,stopped,_,_,before,⟨after.array,before.extra.trans after.extra,
    fun j ne => (after.other j ne).trans (before.other j ne)⟩,past,
    blocked before.array ((TransferVM.request handles).mp hit)⟩

end JsProof.JSCert.Registered.ArrayTransfer
