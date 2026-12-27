import Test262ThrowTypeRealm
import Test262PropertyHelper

/-!
The pinned verifyProperty here requests flags, without a value or
writability test. Its delete is followed by DefineOwnProperty when
restore is true. The ordinary Get and Set paths record receivers,
arguments and the called accessor before TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

structure Invocation where
  fn : ObjectId
  receiver : V
  args : List V
  deriving Repr

abbrev Store := Heap (List Invocation)

def initial (layout : Accessors) : Store :=
  { nodes := [
      addRestricted {prototype := some parent} layout,
      {},{prototype := some proto,extensible := false},
      {prototype := some proto},{prototype := some proto},
      {prototype := some proto},{prototype := some proto},
      {prototype := some proto} ]
    extra := [] }

def callable (i : ObjectId) : Bool := decide (thrower ≤ i ∧ i ≤ 6)

def invoke : Calls (List Invocation) := fun id receiver args h =>
  if callable id then
    (.typeError,{h with extra := ⟨id,receiver,args⟩ :: h.extra})
  else (.normal .undef,h)

def snapshot (h : Store) (k : Name) : Option Descriptor := do
  (← h.node proto).own k.key

def recover (h : Store) (k : Name) (d : Descriptor) : Option Store := do
  let o ← h.node proto
  let after ← Objects.Properties.define o k.key (.full d)
  return h.setNode proto after

def verify (h : Store) (k : Name) (e c restore : Bool) : Option Store := do
  let d ← snapshot h k
  guard (d.enumerable == e && d.configurable == c && !e && c)
  let (.normal true,t) ← Test262.Properties.delete h proto k.key | none
  let o ← t.node proto
  guard (o.own k.key).isNone
  if restore then recover t k d else return t

def functionObject : Object := {prototype := some proto}

def argumentsObject (strict : Bool) (fn : ObjectId) : Object :=
  ArgumentScripts.withMethods strict (Arguments.visible parent [])
    (if strict then thrower else fn) iterator

-- In the two setters the RHS is either the named function expression
-- or the fresh arguments object of the zero-argument assertion callback.
def rhs (h : Store) (strict : Bool) (op : Access) : Option V × Store :=
  let (fn,t) := h.allocate functionObject
  match op with
  | .get => (none,t)
  | .setFunction _ => (some (.object fn),t)
  | .setArguments =>
    let (i,u) := t.allocate (argumentsObject strict fn)
    (some (.object i),u)

def attempt (h : Store) (k : Name) : Option V → Option Store
  | none => do
    let (.typeError,t) ← Objects.get invoke h proto k.key (.object proto) 2 | none
    return t
  | some value => do
    let (.typeError,t) ← Objects.set invoke h proto k.key value (.object proto) 2 | none
    return t

def trial (h : Store) (strict : Bool) (k : Name) (op : Access) : Option Store :=
  let (v,t) := rhs h strict op
  attempt t k v

theorem initial_slots (layout : Accessors) (k : Name) :
    snapshot (initial layout) k = some (pair layout k) :=
  installed _ layout k

theorem standard_slot (k : Name) :
    snapshot (initial (standard thrower)) k =
      some (.accessor (some thrower) (some thrower) false true) :=
  initial_slots _ k

theorem strict_actuals (f : ObjectId) :
    (argumentsObject true f).own ArgumentScripts.calleeKey =
      some (.accessor (some thrower) (some thrower) false false) :=
  ArgumentScripts.own_callee true _ _ _

theorem sloppy_actuals (f : ObjectId) :
    (argumentsObject false f).own ArgumentScripts.calleeKey =
      some (.data (.object f) true false true) :=
  ArgumentScripts.own_callee false _ _ _

theorem getter {h : Store} {k : Name} {o id s e c}
    (node : h.node proto = some o)
    (own : o.own k.key = some (.accessor (some id) s e c))
    (known : callable id = true) :
    Get invoke h proto k.key (.object proto) 2
      (.typeError,{h with extra := ⟨id,.object proto,[]⟩::h.extra}) := by
  refine ⟨_,.own node own,?_⟩
  have actual : invoke id (.object proto) [] h =
      (.typeError,{h with extra := ⟨id,.object proto,[]⟩::h.extra}) := by
    rw [invoke,known]; rfl
  rw [← actual]
  exact .getter

theorem setter {h : Store} {k : Name} {o id g e c}
    (node : h.node proto = some o)
    (own : o.own k.key = some (.accessor g (some id) e c))
    (known : callable id = true) (v : V) :
    Set invoke h proto k.key v (.object proto) 2
      (.typeError,{h with extra := ⟨id,.object proto,[v]⟩::h.extra}) := by
  refine ⟨_,.own node own,?_⟩
  have actual : Outcome.map (fun _ => true) (invoke id (.object proto) [v] h) =
      (.typeError,{h with extra := ⟨id,.object proto,[v]⟩::h.extra}) := by
    rw [invoke,known]; rfl
  rw [← actual]
  exact .setter

inductive Raises (h : Store) (k : Name) : Option V → Store → Prop where
  | read : Get invoke h proto k.key (.object proto) 2 (.typeError,t) → Raises h k none t
  | write : Set invoke h proto k.key v (.object proto) 2 (.typeError,t) → Raises h k (some v) t

theorem attempt_iff {h k v t} : attempt h k v = some t ↔ Raises h k v t := by
  constructor
  · intro ok
    cases v with
    | none =>
      rw [attempt] at ok
      obtain ⟨⟨result,after⟩,run,ok⟩ := unpack ok
      cases result <;> cases ok
      exact .read (get_iff.mpr run)
    | some v =>
      rw [attempt] at ok
      obtain ⟨⟨result,after⟩,run,ok⟩ := unpack ok
      cases result <;> cases ok
      exact .write (set_iff.mpr run)
  · intro tr
    cases tr with
    | read r => rw [attempt,get_iff.mp r]; rfl
    | write r => rw [attempt,set_iff.mp r]; rfl
end JsProof.Test262.ThrowType
