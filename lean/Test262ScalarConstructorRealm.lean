import Test262PrototypeGuardsFacts
import Test262IntrinsicOwnMaterialize
import ObjectForInSilent

/-!
Projection of the standard Boolean and BigInt constructor own properties. The ordinary Function and Object prototypes use the existing realm tables. Non-enumerability is checked for the entire chain, including inherited ordinary properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarConstructor
open JsProof.Values JsProof.Objects
open PrototypeGlobals (key parent root global ctor functionPrototype objectPrototype)
open IntrinsicOwn (Reads Present)
open PrototypeGuards (Fixed Refuses)

def boolId := PrototypeGlobals.nodes.length
def bigintId := boolId + 1
def boolProto := boolId + 2
def bigintProto := boolId + 3

def bind (name : String) (id : ObjectId) (o : Object) :=
  o.put (key name) (PrototypeGlobals.reference id)

def env := bind "BigInt" bigintId (bind "Boolean" boolId PrototypeGlobals.globalObject)
def boolNode := ctor "Boolean" boolProto

def statics (name : String) :=
  (Properties.standard name).filter (fun m => m.owner == [name])

def bigintNode := PrototypeGlobals.install (statics "BigInt") (boolId + 4) (ctor "BigInt" bigintProto)

def builtins : List Object :=
  [boolNode,bigintNode,{prototype := some root},{prototype := some root}] ++
    (statics "BigInt").map PrototypeGlobals.builtin

def fresh : Heap Unit :=
  let h : Heap Unit := ⟨PrototypeGlobals.nodes ++ builtins,()⟩
  h.setNode global env

def prototypeKey := key "prototype"
def protoValue := Objects.Value.object boolProto
def descriptor := Descriptor.data protoValue false false false

theorem static_tables : statics "Boolean" = [] ∧
    (statics "BigInt").map (fun m => (m.key,m.length)) = [("asIntN",2),("asUintN",2)] :=
  ⟨rfl,rfl⟩

theorem builtin_links : fresh.node global = some env ∧
    Reads fresh global (key "Boolean") (.object boolId) ∧
    Reads fresh global (key "BigInt") (.object bigintId) := by
  refine ⟨rfl,?_,?_⟩ <;> intro call <;> apply get_iff.mpr <;> rfl

theorem present : fresh.node boolId = some boolNode ∧
    boolNode.own prototypeKey = some descriptor :=
  ⟨rfl,PrototypeGlobals.ctor_prototype _ _⟩

theorem fixed : Fixed fresh boolId prototypeKey protoValue :=
  ⟨_,present.1,present.2⟩

def invisible : List (Key × Descriptor) → Bool
  | [] => true
  | (_,d)::ds => !d.enumerable && invisible ds

theorem invisible_own {xs : List (Key × Descriptor)}
    (covered : invisible xs = true)
    (hit : ({properties := xs} : Object).own k = some d) :
    d.enumerable = false := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    change (if k = a then some b else ({properties := xs} : Object).own k) = some d at hit
    rw [invisible,Bool.and_eq_true,Bool.not_eq_true'] at covered
    split at hit
    · cases hit
      exact covered.1
    · exact ih covered.2 hit

theorem quiet_node {h : Heap S} {i : ObjectId} {o : Object}
    (node : h.node i = some o) (inert : invisible o.properties = true)
    (next : ForIn.Silent h o.prototype) : ForIn.Silent h (some i) :=
  .link node (fun _ _ hit => invisible_own inert hit) next

theorem quiet : ForIn.Silent fresh (some boolId) :=
  quiet_node present.1 rfl (quiet_node (o:=functionPrototype) (i:=parent) rfl rfl
    (quiet_node (o:=objectPrototype) (i:=root) rfl rfl .stop))

theorem no_iterations (body : ForIn.Body Unit) :
    ForIn.Walk body fresh (ForIn.start boolId) [] fresh ∧
    (∀ ks t, ForIn.Walk body fresh (ForIn.start boolId) ks t → ks = [] ∧ t = fresh) :=
  ⟨quiet.no_visits body,fun _ _ run => quiet.only run⟩

end JsProof.Test262.ScalarConstructor
