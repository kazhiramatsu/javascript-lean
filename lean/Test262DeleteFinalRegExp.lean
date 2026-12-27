import Test262DeleteFinalRead

/-!
An empty, flagless RegExp constructor followed by a deletion on the
constructor itself. The instance's lastIndex remains a writable own
property. The intrinsic matcher is never invoked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteFinal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Deletion.StrictLoop

namespace Length

def proto := AssignmentVariable.initial.nodes.length
def ctor := proto + 1
def instanceId := ctor + 1
def function : Object :=
  (ObjectBox.functionObject 2).put (key "prototype") (.data (.object proto) false false false)
def receiver : Object := {prototype := some proto,properties :=
  [(key "lastIndex",.data .undef true false false)]}

def prepare : Option World := do
  let (_,h) := AssignmentVariable.initial.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (_,t) := h.allocate function
  let obj ← t.node global
  let s := t.setNode global (obj.put (key "RegExp") (DeleteOrdinary.replaceable (.object ctor)))
  AssignmentVariable.prepare s [.declare "a" none,.declare "b" none]

def construct (strict : Bool) (h : World) : Option (Outcome State V) := do
  let (.normal (.object fn),t) ← AssignmentVariable.read strict "RegExp" h | none
  guard (decide (fn = ctor))
  let .object parent ← ObjectBox.read t fn (key "prototype") | none
  let (id,u) := t.allocate {receiver with prototype := some parent}
  let (.normal true,z) ← Objects.set CompoundAccess.plain.calls u id (key "lastIndex")
    (num 0) (.object id) u.nodes.length | none
  return (.normal (.object id),z)

def first (strict : Bool) (h : World) :=
  Target.assign strict (construct strict) (.binding "a") h

def removeLength (strict : Bool) (h : World) :=
  (DeleteOrdinary.Ref.run strict scope (.member "RegExp" (str "length")) h).map (Outcome.map flag)

def last (strict : Bool) (h : World) :=
  Target.assign strict (removeLength strict) (.binding "b") h

def run (strict : Bool) : Option World := do
  let h ← prepare
  let (.normal _,t) ← first strict h | none
  let (.normal _,u) ← last strict t | none
  return u

def Empty (h t : World) : Prop :=
  (∀ now, Constructors.Initialized now .regexpEmpty (.prototype "RegExp") [.instance "RegExp"]) ∧
  ObjectBox.read h ctor (key "prototype") = some (.object proto) ∧
  h.node instanceId = none ∧ h.allocate receiver = (instanceId,(h.allocate receiver).2) ∧
  Objects.Set CompoundAccess.plain.calls (h.allocate receiver).2 instanceId (key "lastIndex")
    (num 0) (.object instanceId) (h.allocate receiver).2.nodes.length (.normal true,t)

def Verified (strict : Bool) : Prop :=
  ∃ h created t deleted u obj, prepare = some h ∧
    Empty h created ∧ construct strict h = some (.normal (.object instanceId),created) ∧
    first strict h = some (.normal (.object instanceId),t) ∧
    t.node ctor = some function ∧
    function.own (key "length") = some (.data (num 2) false false true) ∧
    Deletion.Removed t ctor (key "length") (.normal true,deleted) ∧
    removeLength strict t = some (.normal (flag true),deleted) ∧
    last strict t = some (.normal (flag true),u) ∧
    u.node ctor = some (function.erase (key "length")) ∧
    (function.erase (key "length")).own (key "length") = none ∧
    u.node instanceId = some obj ∧ obj.prototype = some proto ∧
    obj.own (key "lastIndex") = some (.data (num 0) true false false) ∧
    AssignmentVariable.read strict "a" u = some (.normal (.object instanceId),u) ∧
    AssignmentVariable.read strict "b" u = some (.normal (flag true),u) ∧ run strict = some u

set_option maxHeartbeats 2200000

theorem verified (strict : Bool) : Verified strict := by
  cases strict <;>
    refine ⟨_,_,_,_,_,_,rfl,?_,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact Deletion.remove_iff.mp rfl
    | exact ⟨fun _ => .regexp,rfl,rfl,rfl,Objects.set_iff.mpr rfl⟩

theorem checked (strict : Bool) : (run strict).isSome = true ↔ Verified strict := by
  constructor
  · intro _;exact verified strict
  · intro _;cases strict <;> rfl

end Length

def Walked (strict : Bool) (skip marker : Text) : Prop :=
  strict = true ∧ ∀ (h : World) i o, h.node i = some o → (names o).length ≤ Arrays.maxLength →
    ∀ factory : Arrays.Factory State, ∃ j t xs u,
      Checked factory CompoundAccess.plain skip h i o j t xs u ∧
      xs.length = (names o).length ∧
      ∀ x, x ∈ xs → x.result marker ≠ some (flag false)

theorem walked_iff {strict : Bool} {skip marker : Text} :
    strict = true ↔ Walked strict skip marker := by
  constructor
  · intro mode
    refine ⟨mode,?_⟩
    intro h i o node room factory
    obtain ⟨j,t,xs,u,ok⟩ := checked node room factory CompoundAccess.plain skip
    exact ⟨j,t,xs,u,ok,ok.complete.1,ok.complete.2.2.2 marker⟩
  · exact fun ok => ok.1
end JsProof.Test262.DeleteFinal
