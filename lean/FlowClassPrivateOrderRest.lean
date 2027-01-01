import FlowClassPrivateOrderRead
import FlowRun

/-! A rest target is initialized even when its source has no elements or
    keys. The failed subsequent write keeps that allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateFields.FieldFlow (allocate)
open Flow.ObjectEffect (normal normal_iff)

def gather (list : Bool) (src : ObjectId) : Operation V :=
  let obj := if list then array [] else ({} : Object)
  (allocate obj).bind fun id =>
  if list then
    normal (getAt src Assign.lengthKey) fun size =>
    (expect size (num 0)).bind fun _ => .done (.normal (.object id))
  else
    normal (lift fun h => (Copy.operations (Assign.ordinary inert)).keys h src) fun keys =>
    (expect keys []).bind fun _ => .done (.normal (.object id))

theorem empty_object {src} (empty : h.node src = some {}) :
    Runs machine (gather false src) h (.normal (.object h.nodes.length)) (h.allocate {}).2 := by
  have snapshot : (Copy.operations (Assign.ordinary inert)).keys (h.allocate {}).2 src =
      some (.normal [],(h.allocate {}).2) :=
    Assign.ordinary_keys (Heap.allocate_preserves empty ({} : Object)) inert Assign.noBox
  dsimp only [gather,ClassPrivateFields.FieldFlow.allocate]
  rw [allocate_step,ite_eq_right (by decide)]
  exact normal_iff.mpr ⟨_,_,Runs.action_iff.mpr snapshot,Runs.bind_iff.mpr
    ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,.done ..⟩⟩

theorem empty_array {src} (empty : h.node src = some (array [])) :
    Runs machine (gather true src) h (.normal (.object h.nodes.length))
      (h.allocate (array [])).2 := by
  have kept := Heap.allocate_preserves empty (array [])
  have length := data_read (v := num 0) (k := Assign.lengthKey)
    (b := true) (e := false) (c := false) (live h (array [])) kept rfl
  dsimp only [gather,ClassPrivateFields.FieldFlow.allocate]
  rw [allocate_step,ite_eq_left rfl]
  exact normal_iff.mpr ⟨_,_,Runs.action_iff.mpr length,Runs.bind_iff.mpr
    ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,.done ..⟩⟩

theorem write_missing {rhs : Operation V} {v} (ran : Runs machine rhs h (.normal v) t)
    (absent : Classes.findSlot t a = none) :
    Runs machine (assign (some a) rhs) h .typeError t :=
  Runs.bind_iff.mpr ⟨_,_,(resolve_iff (some a)).mpr rfl,Runs.bind_iff.mpr
    ⟨_,_,ran,Runs.bind_iff.mpr
      ⟨_,_,(write_iff ..).mpr (missing absent v),.done ..⟩⟩⟩

def rest (list : Bool) (a : Address) : Operation V :=
  (restCursor list).bind fun c => assign (some a) (gather list c.1)

theorem rest_result (list : Bool) (absent : Classes.findSlot h a = none) :
    let c := emptyCursor h list
    let obj := if list then array [] else ({} : Object)
    Runs machine (rest list a) h .typeError (c.heap.allocate obj).2 := by
  dsimp only
  rw [rest,rest_cursor]
  cases list
  · exact write_missing (empty_object (h.node_allocate _)) absent
  · exact write_missing (empty_array (Heap.allocate_preserves (h.node_allocate _) ({} : Object))) absent

theorem anchored {W Q R B : Type} {sys : Flow.System W Q R}
    {op : Flow.Plan W Q R B} {s u : W} {v : B}
    {result : Option (B × W)}
    (ran : Runs sys op s v u) (computed : result = some (v,u)) {b t} :
    Runs sys op s b t ↔ result = some (b,t) := by
  constructor
  · intro other
    exact computed.trans (congrArg some (pair_iff.mpr (ran.deterministic other)))
  · intro other
    cases Option.some.inj (computed.symm.trans other)
    exact ran

theorem rest_iff {list out} (absent : Classes.findSlot h a = none) :
    Runs machine (rest list a) h out t ↔ Rest list a h (out,t) :=
  (anchored (rest_result list absent) (rest_missing list absent)).trans ClassPrivateOrder.rest_iff

end JsProof.Test262.ClassPrivateOrder.OrderFlow
