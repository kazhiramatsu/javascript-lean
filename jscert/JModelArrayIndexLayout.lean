import JModelArrayIndexVM
import FlowForInWalk
import Test262ArrayPrototypeIndex

/-!
Install the prototype entry before the own entry. The second definition
uses the array's own fields regardless of the prototype entry. Cleanup
mutates only the prototype without shrinking either length. Enumeration
and method lookup use the installed heap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000
namespace JsProof.JSCert.Registered.IndexLayout
open Test262 Objects
open Objects.Arrays
open ArrayLengthRestore (Memory)
open ArrayPrototypePair (initial hooks)
open Assign (indexKey)
open ArrayLengthVM (Run Read read_iff)
open ArrayIndexVM (Installed installed_iff erase_iff)
variable {access : Bool} {v i : Nat} {h t : Memory} {o : Object}

def Setup (access : Bool) (v i : Nat) (h : Memory) :=
  ∃ t, Installed hooks 4 (initial access v) 6 (indexKey i) (.descriptor 2) t ∧
    Installed hooks 4 t 1 (indexKey i) (.descriptor 3) h

theorem setup_iff : Setup access v i h ↔ ArrayPrototypePair.Built access v i h :=
  exists_congr fun _ => and_congr installed_iff installed_iff

theorem setup_unique (one : Setup access v i h) (two : Setup access v i t) : h = t := by
  obtain ⟨_,a,b⟩ := one
  obtain ⟨_,c,d⟩ := two
  cases ArrayIndexVM.unique a c
  exact ArrayIndexVM.unique b d

def Query (h : Memory) (id : ObjectId) (q : EnumerateOwnFlag.Query) (o : Object) :=
  Read EnumerateOwnFlag.hooks.call h id q.method (.object id) 4 (.normal (.object q.id),h) ∧
  h.node id = some o

theorem query_iff {q : EnumerateOwnFlag.Query} :
    Query h i q o ↔ EnumerateOwnFlag.CallsQuery h i q o :=
  and_congr read_iff Iff.rfl

def Enumerated (h : Memory) (id : ObjectId) (ks : List Values.Text) :=
  Flow.ForInLoop.Completed (Flow.ForInLoop.compile ForIn.still) h (ForIn.start id) ks h

theorem enumerated_iff {ks} :
    Enumerated h i ks ↔ ForIn.Walk ForIn.still h (ForIn.start i) ks h :=
  Flow.ForInLoop.completed_iff (Flow.ForInLoop.models _)

theorem membership {ks} (walk : Enumerated h i ks) :
    ks.Nodup ∧ ∀ k, k ∈ ks ↔ ForIn.Visible h (some i) k :=
  ⟨Flow.ForInLoop.no_duplicates walk,((enumerated_iff.mp walk).exact i).2.2⟩

theorem own_visible {ks k d} (walk : Enumerated h i ks) (node : h.node i = some o)
    (own : o.own (.string k) = some d) : k ∈ ks ↔ d.enumerable = true :=
  ((membership walk).2 k).trans (ForIn.own_visible node own)

def Clean (h : Memory) (i : Nat) (t : Memory) :=
  Run (ArrayIndexVM.erase 6 (indexKey i)) h (.normal true,t) ∧
    t.node 1 = h.node 1 ∧
    ∃ o next, h.node 6 = some o ∧ t.node 6 = some next ∧
      lengthOf o = some (i+1,true) ∧ lengthOf next = some (i+1,true) ∧
      next.own (indexKey i) = none ∧
      ∀ q, q ≠ indexKey i → next.own q = o.own q

theorem clean_iff : Clean h i t ↔ ArrayPrototypePair.Clean h i t :=
  ⟨fun ⟨del,rest⟩ => ⟨erase_iff.mp del,fun _ => rfl,rest⟩,
    fun ⟨del,_,rest⟩ => ⟨erase_iff.mpr del,rest⟩⟩

theorem clean_frame (ok : Clean h i t) (j : ObjectId) (ne : j ≠ 6) : t.node j = h.node j := by
  have deleted := erase_iff.mp ok.1
  generalize eq : (Objects.Completion.normal true,t) = out at deleted
  cases deleted with
  | missing => cases eq; rfl
  | locked => cases eq
  | erase => cases eq; exact Heap.node_setNode_other _ ne _

end JsProof.JSCert.Registered.IndexLayout
