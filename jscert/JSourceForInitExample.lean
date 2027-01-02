import JSourceForInitName
import JPreservationBranchExample

/-! Read a throwing inherited accessor before a false loop guard. The global binding already exists, and all receiver and lookup premises are discharged. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

def ForInit.items (valid : Text.Valid word) (dot : Bool) (tail : Items) : Items :=
  F.sym47 (F.sym42 (HeapReplay.key ForInit.nan_valid.1)
    (F.Some_1 (Receiver.access (HeapReplay.key valid) dot))) tail

theorem ForInit.stopped (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (more : Typed.Invariant.Source (.seq itemType) rest.val) :
    ForInit.Failed cfg (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (ForInit.items valid.1 dot rest) (Accessor.read_error valid.1) := by
  have ready := (Accessor.final valid.1 Accessor.restricted_live).state
  have self := Receiver.child valid.1 Accessor.restricted_live
  have src := (Receiver.target ready self (key := HeapReplay.key valid.1)
    rfl valid cfg strict dot).source
  exact ForInit.first (ForInit.resolved valid.1 strict) src (Accessor.stops valid cfg strict dot) more

theorem ForInit.early (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (more : Typed.Invariant.Source (.seq itemType) rest.val)
    (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hb : body.val.ok = true) :
    Execution.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (F.stat_for_var_5 labs (ForInit.items valid.1 dot rest) guard change body) out) ↔
      out.val = done (TypeErrorBox.outHeap (Accessor.poisoned valid.1) 3)
        (Concrete.result "throw" (Heap.address 3)) := by
  have ready := Accessor.final valid.1 Accessor.restricted_live
  have image := TypeErrorBox.abrupt ready.state ready.alloc
  exact ((ForInit.stopped valid cfg strict dot more).loop hl hg hc hb).trans
    ⟨fun h => h ▸ image,fun h => Subtype.ext (h.trans image.symm)⟩

def ForInit.test := F.Some_1 (Branch.literal false)
def ForInit.empty := F.stat_block_1 F.nil_0
def ForInit.program (valid : Text.Valid word) (dot : Bool) :=
  F.stat_for_var_5 F.nil_0 (ForInit.items valid dot F.nil_0)
    ForInit.test F.None_0 ForInit.empty

theorem ForInit.test_ok : ForInit.test.val.ok = true := by
  apply ForLoop.some_clean
  rw [Branch.literal]
  change (op {} "expr_literal" [.node "literal_bool" [flag false]]).ok = true
  rw [node_eq r256 (single_ok (Typed.Invariant.Source.clean (.boolLiteral false)))]
  simp [T.ok,flag]

theorem ForInit.empty_ok : ForInit.empty.val.ok = true := by
  rw [ForInit.empty,Sequence.block_code Sequence.nil_list .nil]
  exact (Sequence.block_source .nil).clean

theorem ForInit.no_items : Typed.Invariant.Source (.seq itemType) (@F.nil_0 itemType).val := by
  rw [show (@F.nil_0 itemType).val = nilV from compute_eq (xs := []) r321 rfl rfl]
  exact .nil

theorem ForInit.no_labels : (@F.nil_0 .t_label).val.ok = true := by
  rw [show (@F.nil_0 .t_label).val = nilV from compute_eq (xs := []) r321 rfl rfl]
  exact (Typed.Invariant.Source.nil (a:=.t_label)).clean

theorem ForInit.program_iff (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (out : E .t_out) :
    Execution.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (ForInit.program valid.1 dot) out) ↔
      out.val = done (TypeErrorBox.outHeap (Accessor.poisoned valid.1) 3)
        (Concrete.result "throw" (Heap.address 3)) :=
  ForInit.early valid cfg strict dot ForInit.no_items ForInit.no_labels ForInit.test_ok
    ForLoop.no_init_clean ForInit.empty_ok

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ForInit.stopped
#print axioms JsProof.JSCert.Source.ForInit.early
#print axioms JsProof.JSCert.Source.ForInit.test_ok
#print axioms JsProof.JSCert.Source.ForInit.empty_ok
#print axioms JsProof.JSCert.Source.ForInit.no_items
#print axioms JsProof.JSCert.Source.ForInit.no_labels
#print axioms JsProof.JSCert.Source.ForInit.program_iff
