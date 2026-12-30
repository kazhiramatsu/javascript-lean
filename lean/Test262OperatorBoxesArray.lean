import Test262BinaryEval
import ObjectArrayCreate
import ObjectArrayJoinDispatch

/-!
The ordinary conversion protocol gains an Array prototype and its two method identities. A missing join bound or an unsupported conversion blocks execution. The bound covers the admitted constructor argument lists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)

def arrayProto := BinaryScript.initial.nodes.length
def stringFn := arrayProto+1
def joinFn := arrayProto+2

def arrayPrototype : Object :=
  let o := Arrays.build (some ObjectBox.Brand.ordinary.prototype) 0 []
  {o with properties := [
    (Conversion.toStringKey,.data (.object stringFn) true false true),
    (ArrayJoin.joinKey,.data (.object joinFn) true false true)] ++ o.properties}

def initial : World :=
  let h := BinaryScript.initial
  {h with nodes := h.nodes ++ [arrayPrototype,ObjectBox.functionObject 0,ObjectBox.functionObject 1]}

theorem installed :
    BinaryScript.readData initial arrayProto Conversion.toStringKey = some (.object stringFn) ∧
    BinaryScript.readData initial arrayProto ArrayJoin.joinKey = some (.object joinFn) ∧
    BinaryScript.readData initial arrayProto Conversion.valueOfKey =
      some (.object ObjectBox.Brand.ordinary.method) := ⟨rfl,rfl,rfl⟩

def makeArray (h : World) (vs : List V) : Option (V × World) := do
  let o ← Arrays.construct (some arrayProto) vs
  let (i,t) := h.allocate o
  pure (.object i,t)

def Distributed (h : World) (vs : List V) (v : V) (t : World) :=
  ∃ o, Arrays.Constructs (some arrayProto) vs (some o) ∧
    v = .object h.nodes.length ∧ t = (h.allocate o).2

theorem made_iff {h vs v t} : makeArray h vs = some (v,t) ↔ Distributed h vs v t := by
  constructor
  · intro ok
    obtain ⟨o,done,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨o,Arrays.construct_iff.mp done,rfl,rfl⟩
  · rintro ⟨o,done,rfl,rfl⟩
    rw [makeArray,done.run]
    rfl

def base : ArraySearch.Ops State where
  get := BinaryScript.conversion.get
  box _ _ := none
  has _ _ _ := none
  convert h
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def joinOps : ArrayJoin.Ops State where
  base := base
  text h v := do pure (.normal (← ObjectBox.text v),h)

def asValue (s : Text) : V := .primitive (.text s)

def joined (h : World) (self : V) :=
  (ArrayJoin.invoke joinOps (record h joinFn self []) self .undef 12).map
    (Outcome.map asValue)

def Joined (h : World) (self : V) (out : Outcome State V) :=
  ∃ value work, ArrayJoin.Executes joinOps (record h joinFn self []) self .undef value work ∧
    work ≤ 12 ∧ Outcome.map asValue value = out

theorem joined_iff {h self out} : joined h self = some out ↔ Joined h self out := by
  constructor
  · intro ok
    obtain ⟨value,ran,eq⟩ := Assign.map_some ok
    obtain ⟨work,steps,cost⟩ := ArrayJoin.invoke_iff.mp ran
    exact ⟨value,work,steps,cost,eq⟩
  · rintro ⟨value,work,steps,cost,rfl⟩
    rw [joined,ArrayJoin.invoke_iff.mpr ⟨work,steps,cost⟩]
    rfl

def dispatch : ArrayJoin.Dispatch State where
  base := base
  callable _ f := decide (f = .object joinFn)
  intrinsic := .object BinaryScript.stringId
  call h f self args := if f = .object joinFn ∧ args = [] then joined h self else none

def convertMethod (h : World) (f self : V) (args : List V) : Option (Outcome State V) :=
  if f = .object stringFn then
    if args = [] then ArrayJoin.stringify dispatch (record h stringFn self []) self else none
  else BinaryScript.conversion.call h f self args

def conversion : Conversion.Operations State :=
  {BinaryScript.conversion with
    callable := fun h f => decide (f = .object stringFn) || BinaryScript.conversion.callable h f
    call := convertMethod}

def arithmetic := {BinaryScript.arithmetic with conversion := conversion}

theorem selected {h : World} {i t : ObjectId} {u : World}
    (read : base.get (record h stringFn (.object i) []) t ArrayJoin.joinKey =
      some (.normal (.object joinFn),u)) (same : t = i) :
    convertMethod h (.object stringFn) (.object i) [] = joined u (.object i) := by
  subst t
  change ArrayJoin.stringify dispatch (record h stringFn (.object i) []) (.object i) = _
  rw [ArrayJoin.selected (boxed := rfl) (prop := read) (works := rfl)]
  rfl

end JsProof.Test262.OperatorBoxes
