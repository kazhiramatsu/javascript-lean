import Test262Reflexivity
import ObjectIntlIntrinsicTarget
import Test262IntlConstructionRealm
import ObjectDefineProperty

/-!
Use the public Intl object only for the guard or testIntl.js's taintDataProperty. Model descriptor conversion, replacement of configurable data by a setter-only accessor, and its observable read and write behavior. The default-option controls instead assign an inherited value to Object.prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.Intrinsic (Route)
open Intl.Options (field)
open IntlConstruction (root global ctor proto objectProto names plain initial Selected)
open Properties (defineProperty)
abbrev Memory := Heap Unit
abbrev V := Objects.Value

def hook : ObjectId := 11
def desc : ObjectId := 12
def marker : ObjectId := 13

def obj := (initial .number).node objectProto |>.getD {}
def descriptor : Object :=
  {prototype:=some 0,properties:=[(field "set",.fresh (.object hook)),
    (field "enumerable",.fresh (.primitive (.flag false))),
    (field "configurable",.fresh (.primitive (.flag true)))]}

def before (k : Route) : Memory :=
  ⟨(initial k.service).nodes ++ [plain,descriptor,plain],()⟩
def tainted (k : Route) :=
  (names k.service).put (field k.service.name) (.accessor none (some hook) false true)

def altered (k : Route) := obj.put (field k.key) (.fresh k.injected)
def frame (k : Route) (poison : Bool) :=
  if poison then (before k).setNode objectProto (altered k)
  else (before k).setNode root (tainted k)

def call : Calls Unit := fun id _ _ h =>
  if id = hook then (.throwValue (.object marker),h) else (.typeError,h)

def helpers : Properties.Hooks Unit := ⟨call,fun _ i => decide (i = hook)⟩

structure Tainted (k : Route) : Prop where
  definition : defineProperty .object helpers (before k) 2 (.object root)
    (field k.service.name) (.object desc) = some (.normal (.object root),frame k false)
  property : (frame k false).node root = some (tainted k)
  laterRead : Get call (frame k false) root (field k.service.name) (.object root) 1
    (.normal .undef,frame k false)
  laterWrite : ∀ v, set call (frame k false) root (field k.service.name) v (.object root) 1 =
    some (.throwValue (.object marker),frame k false)

structure Inherited (k : Route) : Prop where
  assignment : set call (before k) objectProto (field k.key) k.injected (.object objectProto) 1 =
    some (.normal true,frame k true)
  property : (frame k true).node objectProto = some (altered k)
  ordinary : let h := frame k true
    Get call (h.allocate plain).2 h.nodes.length (field k.key) (.object h.nodes.length) 2
      (.normal k.injected,(h.allocate plain).2)
  unchanged : Selected k.service (frame k true)

theorem selected (k : Route) : Selected k.service (before k) := by
  apply IntlConstruction.selected
  cases k <;> kernel_rfl

theorem exposed (k : Route) : Tainted k := by
  have present : (frame k false).node root = some (tainted k) := by cases k <;> rfl
  refine ⟨?_,present,Objects.get_iff.mpr (by cases k <;> rfl),?_⟩
  · cases k <;> kernel_rfl
  · intro v;cases k <;> rfl

theorem inherited (k : Route) : Inherited k := by
  have present : (frame k true).node objectProto = some (altered k) := by cases k <;> rfl
  refine ⟨?_,present,?_,?_⟩
  · cases k <;> kernel_rfl
  · refine ⟨_,.parent (Heap.node_allocate _ plain) rfl rfl
      (.own (Heap.allocate_preserves present _) (Object.own_put _ _ _)),.data⟩
  · apply IntlConstruction.selected; cases k <;> kernel_rfl

end JsProof.Test262.IntlIntrinsic
