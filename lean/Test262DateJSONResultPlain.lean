import Test262DateJSONResultDate
import ObjectCopyData

/-!
The ordinary receiver is created after the first comparison. A property
initializer allocates a function, closes over an earlier object identity
and writes a fresh data property. The stored object is returned unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.DateJSONResult
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V key)
open DateHintRealm (fn)

inductive Reference where
  | date
  | saved
  deriving Repr, Lean.ToExpr, DecidableEq

def Reference.value : Reference → V
  | .date => receiver
  | .saved => .object 23

def empty : Object := {prototype := some 7}

def saved (n : Int) := ((stamp n).heap.allocate empty).2
def base (n : Int) := ((saved n).allocate empty).2
def closure (n : Int) (r : Reference) :=
  register ((base n).allocate fn).2 25 (.yields r.value)
def literal (n : Int) (r : Reference) :=
  (closure n r).setNode 24 (empty.put ToJSON.isoKey (.fresh (.object 25)))

def Allocated (n : Int) (r : Reference) : Prop :=
    (stamp n).heap.node 23 = none ∧ (saved n).node 23 = some empty ∧
    (saved n).node 24 = none ∧ (base n).node 24 = some empty ∧
    (base n).node 25 = none ∧ (closure n r).node 25 = some fn ∧
    find 25 (closure n r).extra.closures = some (.yields r.value) ∧
    Copy.create (closure n r) 24 ToJSON.isoKey (.object 25) =
      some (.normal true,literal n r)

theorem allocated (n : Int) (r : Reference) : Allocated n r :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def after (n : Int) (r : Reference) := DateJSONCall.push (literal n r) 25 (.object 24) []

structure Returned (n : Int) (r : Reference) : Prop where
  json : DateJSONRealm.Method.json.reads (literal n r)
  borrowed : DateJSONRealm.Invocable (literal n r)
  steps : ToJSON.Steps DateJSONCall.ops (literal n r) (.object 24) (.normal r.value,after n r)
  events : (after n r).extra.events = [⟨25,.object 24,[]⟩]
  date : (after n r).node 22 = some (DateRealm.plain DateJSONRealm.realm)
  kept : (after n r).node 23 = some empty

theorem returned (n : Int) (r : Reference) : Returned n r := by
  refine ⟨⟨?_,(fun bad => by cases bad),?_,rfl⟩,⟨rfl,?_⟩,ToJSON.run_iff.mp ?_,rfl,rfl,rfl⟩
  · exact IntrinsicOwn.HasSlot.read
      (show IntrinsicOwn.HasSlot (literal n r) 0 (key "prototype") (.data (.object 1) false false false) from
        ⟨DateHintRealm.owner,rfl,rfl⟩)
  · exact IntrinsicOwn.HasSlot.read
      (show IntrinsicOwn.HasSlot (literal n r) 1 (key "toJSON") (.data (.object 11) true false true) from
        ⟨DateJSONRealm.proto,rfl,rfl⟩)
  · exact fun _ => ⟨_,Search.parent (o := fn) rfl rfl rfl
      (.own (o := DateRealm.Example.box "call" 4) rfl (Object.own_put _ _ _)),.data⟩
  · rfl

theorem identity (x y : Reference) : x.value = y.value ↔ x = y := by
  constructor
  · intro eq; cases x <;> cases y <;> first | rfl | cases eq
  · intro eq; rw [eq]

end JsProof.Test262.DateJSONResult
