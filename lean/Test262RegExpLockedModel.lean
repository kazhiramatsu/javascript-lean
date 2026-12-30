import Test262LockedData
import Test262MethodTraits
import Test262RegExpIteratorRealm
import Test262RegExpParse

/-! Initial RegExp.prototype and lastIndex data properties. The
verifier's default trial on +0 is the number 1. The explicit fresh
function in verifyNotWritable is only compared by identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpLocked
open Objects
open StringScripts (World State)
open PrimitiveHome (key)
open StringMatchIterator (ctor)
open StringFlags (prototype)
open RegExpIterator (globalId initial)

def world := initial.heap
def protoKey := key "prototype"
def indexKey := key "lastIndex"
def zero := Value.primitive (.number .posZero)
def one := Value.primitive (.number (.ofNat 1))
def instanceRealm := RegExpIterator.original false
def trial := world.allocate {prototype := some RegExpIterator.functionPrototype}

def Binding :=
  ∀ call : Calls State, Get call world globalId (key "RegExp") (.object globalId) 1
    (.normal (.object ctor),world)

theorem binding : Binding := by
  intro call
  exact ⟨_,.own (o := (world.node globalId).getD {}) (d := BoxedBrand.link ctor)
    rfl rfl,.data⟩

theorem proto : LockedData.Slot world ctor protoKey (.object prototype) false :=
  ⟨(world.node ctor).getD {},rfl,rfl⟩

theorem cursor : LockedData.Slot instanceRealm.2.heap instanceRealm.1 indexKey zero true :=
  ⟨StringFlags.literal,rfl,rfl⟩

def Allocated :=
  RegExpSyntax.expression false 0 .empty 0 [] = some (.empty,0,[]) ∧
  RegExpIterator.Allocated initial false instanceRealm ∧
  ∀ call : Calls State, ∃ t, LockedData.Verified call instanceRealm.2.heap
    instanceRealm.1 indexKey zero one true t

theorem allocated : Allocated :=
  ⟨rfl,RegExpIterator.allocated _ _,fun call =>
    LockedData.verify call cursor (trial := one) (by decide)⟩

def ReadOnly :=
  world.node trial.1 = none ∧ trial.1 ≠ prototype ∧
  ∀ call : Calls State,
    Get call world ctor protoKey (.object ctor) 1 (.normal (.object prototype),world) ∧
    ∃ t, LockedData.Verified call trial.2 ctor protoKey (.object prototype) (.object trial.1) false t

theorem unchanged : ReadOnly := by
  have fresh : trial.1 ≠ prototype := by decide
  refine ⟨rfl,fresh,fun call => ?_⟩
  obtain ⟨_,node,slot⟩ := proto
  have after : LockedData.Slot trial.2 ctor protoKey (.object prototype) false :=
    ⟨(trial.2.node ctor).getD {},rfl,rfl⟩
  exact ⟨⟨_,.own node slot,.data⟩,LockedData.verify call after (by decide)⟩

def Attempts :=
  LockedData.Slot world ctor protoKey (.object prototype) false ∧
  Deletion.Removed world ctor protoKey (.normal false,world) ∧
  (Deletion.remove world ctor protoKey).map (Deletion.enforce false) = some (.normal false,world) ∧
  (Deletion.remove world ctor protoKey).map (Deletion.enforce true) = some (.typeError,world) ∧
  MethodFacts.Instance 4 2 true ∧ MethodFacts.Instance 5 3 false

theorem refused : Attempts := by
  obtain ⟨_,node,slot⟩ := proto
  have diff := Deletion.locked_status node slot rfl
  exact ⟨proto,.locked node slot rfl,diff.1,diff.2,
    MethodFacts.native_instance,MethodFacts.separate_instance⟩

inductive Program where
  | index (initial : Nat) (writable enumerable configurable : Bool)
  | write (own : Bool) (same : Bool)
  | erase (own deleted : Bool)
  deriving Lean.ToExpr

def check : Program → Bool
  | .index n w e c => decide (n = 0 ∧ w = true ∧ e = false ∧ c = false)
  | .write own same => decide (own = true ∧ same = true)
  | .erase own deleted => decide (own = true ∧ deleted = false)

def Verified (p : Program) := Binding ∧ match p with
  | .index n w e c => (n = 0 ∧ w = true ∧ e = false ∧ c = false) ∧ Allocated
  | .write own same => (own = true ∧ same = true) ∧ ReadOnly
  | .erase own deleted => (own = true ∧ deleted = false) ∧ Attempts

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨binding,?_⟩
  cases p with
  | index => exact ⟨of_decide_eq_true ok,allocated⟩
  | write => exact ⟨of_decide_eq_true ok,unchanged⟩
  | erase => exact ⟨of_decide_eq_true ok,refused⟩

end JsProof.Test262.RegExpLocked
