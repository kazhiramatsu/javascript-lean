import ObjectDefineProperties
import ObjectHasInstanceWalk
import Test262Methods
import Test262BoundInvocationTerms

/-! ObjectDefineProperties on fresh, ordinary string-keyed bags.
The only observations of the intrinsic prototypes are their identities
and the links to Object.prototype. No intrinsic field can be replaced.
No array index or String exotic slot is changed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects
open Values (Datum Text)
abbrev V := Objects.Value

inductive Family where
  | plain | boolean | number | string | function | array | date | regexp
  deriving Lean.ToExpr, Repr

def Family.proto : Family → ObjectId
  | .plain => 0
  | .boolean => 1
  | .number => 2
  | .string => 3
  | .function => 4
  | .array => 5
  | .date => 6
  | .regexp => 7

inductive Global where
  | math | json
  deriving Lean.ToExpr, Repr

def Global.name : Global → String
  | .math => "Math"
  | .json => "JSON"

def Global.slot : Global → ObjectId
  | .math => 8
  | .json => 9

inductive Origin where
  | fresh (family : Family)
  | builtin (space : Global)
  deriving Lean.ToExpr, Repr

def target : ObjectId := 10

def Origin.slot : Origin → ObjectId
  | .fresh _ => 11
  | .builtin ns => ns.slot

def key (x : String) : Key := .string (Assignments.ascii x)
def number (n : Nat) : V := .primitive (.number (.ofNat n))

def openName (source : Origin) (units : Text) : Bool :=
  DescriptorScripts.ordinaryName units && DescriptorScripts.freshField units &&
  (Key.string units).arrayIndex.isNone &&
  !["length","lastIndex","name","caller","arguments","prototype","apply","bind","call"].any
    (fun x => units == Assignments.ascii x) &&
  match source with
  | .fresh _ => true
  | .builtin ns =>
    !(Test262.Properties.standard ns.name).any (fun m => units == Assignments.ascii m.key) &&
    !["E","LN10","LN2","LOG10E","LOG2E","PI","SQRT1_2","SQRT2","rawJSON","isRawJSON"].any
      (fun x => units == Assignments.ascii x)

def plain : Object := {prototype := some 0}

def projected (f : Family) : Object :=
  let node : Object := {prototype := some f.proto}
  match f with
  | .string => node.put (key "length") (.data (number 0) false false false)
  | .array => node.put (key "length") (.data (number 0) true false false)
  | .regexp => node.put (key "lastIndex") (.data (number 0) true false false)
  | .function =>
    let withLength := node.put (key "length") (.data (number 0) false false true)
    withLength.put (key "prototype") (.data (.object 12) true false false)
  | _ => node

inductive Observe where
  | instanceOf (family : Family)
  | equal (space : Global)
  deriving Lean.ToExpr, Repr

inductive Product where
  | empty
  | value (x : Datum)
  | setter
  | invalid (x : Datum)
  deriving Lean.ToExpr, Repr

structure Getter where
  observe : Option Observe
  produce : Product
  deriving Lean.ToExpr, Repr

structure Event where
  fn : ObjectId
  receiver : V
  args : List V
  observed : Option Bool

structure Extra where
  getters : List (ObjectId × Getter) := []
  setters : List ObjectId := []
  events : List Event := []
  result : Bool := false

abbrev Store := Heap Extra

def initial (src : Origin) : Store :=
  let family := match src with | .fresh f => f | .builtin _ => .plain
  ⟨[{},plain,plain,plain,plain,plain,plain,plain,plain,plain,plain,projected family,plain],{}⟩

theorem target_fresh (src : Origin) :
    (initial src).node target = some plain ∧ target ≠ src.slot := by
  constructor
  · rfl
  · cases src with
    | fresh _ => exact (by decide : 10 ≠ 11)
    | builtin g => cases g <;> decide

end JsProof.Test262.DescriptorBag
