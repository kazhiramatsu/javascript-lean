import JModelAssignArrayRefusal

/-! A non-length write returning true installs the replacement and
extends the length exactly for canonical outlying array indices. A
rejected non-length write keeps the original target contents. -/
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

open Objects.Arrays (lengthOf eligible writeElement)
open TransferVM (Prefix Continue)
open Objects.Assign (Event)
variable {xs ys : List Event} {target : ObjectId} {out : Objects.Completion V}
  {sources : List V} {b : Bool}

def Indexed (h : Realm) (i : ObjectId) (k : Key) (v : V) (b : Bool) (t : Realm) :=
  ∃ o n w after, h.node i = some o ∧ o.prototype = none ∧ lengthOf o = some (n,w) ∧
    writeElement o n w k v = (b,after) ∧ t.node i = some after ∧
    (b = false → after = o) ∧
    (b = true → after.own k = o.replacement k v ∧
      lengthOf after = some (if eligible n k then k.arrayIndex.getD 0 + 1 else n,w) ∧
      ∀ q, q ≠ k → q ≠ lengthKey → after.own q = o.own q)

theorem indexed (mark : isArray h i = true) (other : k ≠ lengthKey)
    (hit : methods.write h i k v = some (.normal b,t)) : Indexed h i k v b t := by
  obtain ⟨o,n,w,node,proto,size,desc⟩ := shape mark hit
  rcases desc with ⟨eq,_⟩|⟨_,_,eq⟩
  · exact False.elim (other eq)
  cases result : writeElement o n w k v with
  | mk ok after =>
    rw [result] at eq
    cases eq
    dsimp only
    refine ⟨_,_,_,_,node,proto,size,result,Heap.node_setNode node _,?_,?_⟩
    · intro bad
      subst ok
      exact Objects.Arrays.write_refused result
    · intro yes
      subst ok
      exact ⟨Objects.Arrays.write_readback result,Objects.Arrays.write_length other size result,
        fun _ ne skip => Objects.Arrays.write_frame ne skip result⟩

theorem element (array : isArray h target = true) (other : k ≠ lengthKey)
    (run : Flow.PropertyTransfer.Execution port h (program (.object target) sources)
      ⟨out,t,xs ++ .write i k v (.normal b) :: ys⟩) :
    i = target ∧ ∃ live after next,
      Prefix port h (program (.object target) sources) xs live (.step (.write i k v) next) ∧
      Frame target h live ∧ Frame i live after ∧ Indexed live i k v b after ∧
      Continue port next after (.normal b) out t ys := by
  obtain ⟨live,after,next,past,hit,last⟩ :=
    TransferVM.write.mp ((TransferVM.locate handles).mp run)
  obtain ⟨before,rfl⟩ := at_write array past
  exact ⟨rfl,_,_,_,past,before,one before.array (req := .write i k v) rfl hit,
    indexed before.array other ((TransferVM.request handles).mp hit),last⟩

end JsProof.JSCert.Registered.ArrayTransfer
