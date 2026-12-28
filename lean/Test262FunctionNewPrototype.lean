import Test262FunctionNewRealm

/-!
Prototype substitution, ordinary receivers, inherited calls and the constructor's realm fallback. The field payload is arbitrary throughout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

/-- Static declaration uses global instantiation. The expression variant
allocates the second function when the initializer is evaluated. -/
inductive Form | declaration | expression
  deriving Repr, DecidableEq, Lean.ToExpr

def dataAt (h : Heap S) (i : ObjectId) (name : String) (value : V) (fresh := false) : Heap S :=
  match h.node i with
  | some o =>
    h.setNode i (o.put (key name) (if fresh then .fresh value else .data value true false false))
  | none => h

def proto (form : Form) : Store :=
  let h := prepared "__PROTO"
  match form with
  | .declaration => (ordinary h "__FACTORY" 0).2
  | .expression => h

def typed (form : Form) (x : V) := dataAt (proto form) 5 "type" x true

def factory (form : Form) (x : V) : Store :=
  let t := typed form x
  match form with
  | .declaration => t
  | .expression => (ordinary t "__FACTORY" 0).2

def linked (form : Form) (x : V) := dataAt (factory form x) 7 "prototype" (.object 5)
def born (form : Form) (x : V) := ((linked form x).allocate {prototype := some 5}).2

theorem type_written (call : Calls Unit) (form x) :
    Set call (proto form) 5 (key "type") x (.object 5) 3 (.normal true,typed form x) := by
  cases form <;> exact Objects.set_iff.mpr rfl

theorem order (x) : factory .declaration x = factory .expression x := rfl

/-- The prototype is supplied by the target's data descriptor. The inherited
field belongs to the function, but the lookup receiver is its child. -/
theorem use_function (call : Calls Unit) (form x) :
    Set call (factory form x) 7 (key "prototype") (.object 5) (.object 7) 1 (.normal true,linked form x) ∧
    Base.Constructed call noop 0 7 1 (linked form x) (.normal (.object 8),born form x) ∧
    (born form x).node 8 = some {prototype := some 5} ∧
    Objects.Lineage.contains (born form x) 8 5 = some true ∧
    Get call (born form x) 8 (key "type") (.object 8) 2 (.normal x,born form x) := by
  cases form <;> exact ⟨Objects.set_iff.mpr rfl,Base.construct_iff.mp rfl,rfl,rfl,
    Objects.get_iff.mpr rfl⟩

/-- Callability is an internal method of the value itself. The fresh
ordinary receiver is not a function even with a callable prototype. -/
def requireCall (functions : List ObjectId) (id : ObjectId) (h : Store) : Outcome Unit ObjectId :=
  (if functions.contains id then .normal id else .typeError,h)

theorem not_callable (form x) :
    let h := born form x
    let functions := [1,2,3,5,7]
    Objects.Lineage.contains h 8 5 = some true ∧
    requireCall functions 5 h = (.normal 5,h) ∧
    requireCall functions 8 h = (.typeError,h) := by
  cases form <;> exact ⟨rfl,rfl,rfl⟩

def replaced (x : V) := dataAt (prepared "__FACTORY") 5 "prototype" x
def fromRoot := fun x : V => ((replaced x).allocate {prototype := some 0}).2

theorem non_object (call : Calls Unit) (x : Values.Datum) :
    let v := Objects.Value.primitive x
    let h := replaced v
    Set call (prepared "__FACTORY") 5 (key "prototype") v (.object 5) 1 (.normal true,h) ∧
    Get call h 5 (key "prototype") (.object 5) 1 (.normal v,h) ∧
    Base.Constructed call noop 0 5 1 h (.normal (.object 6),fromRoot v) ∧
    Objects.Lineage.contains (fromRoot v) 6 0 = some true :=
  ⟨Objects.set_iff.mpr rfl,Objects.get_iff.mpr rfl,Base.construct_iff.mp rfl,rfl⟩

def shapeLiteral (x : V) :=
  let a := ((prepared "__FACTORY").allocate {prototype := some 0}).2
  let b := dataAt a 6 "shape" x true
  let (method,c) := ordinary b "printShape" 0
  dataAt c 6 "printShape" (.object method) true

def shapeFactory (x : V) := dataAt (shapeLiteral x) 5 "prototype" (.object 6)
def device (x : V) := ((shapeFactory x).allocate {prototype := some 6}).2

def printShape (call : Calls Unit) (h : Store) (receiver : ObjectId) : Option (Outcome Unit V) := do
  let (.normal (.object 8),t) ← Objects.get call h receiver (key "printShape") (.object receiver) 2
    | none
  Objects.get call t receiver (key "shape") (.object receiver) 2

theorem use_method (call : Calls Unit) (x : V) :
    Set call (shapeLiteral x) 5 (key "prototype") (.object 6) (.object 5) 1 (.normal true,shapeFactory x) ∧
    Base.Constructed call noop 0 5 1 (shapeFactory x) (.normal (.object 9),device x) ∧
    Get call (device x) 9 (key "printShape") (.object 9) 2 (.normal (.object 8),device x) ∧
    Get call (device x) 9 (key "shape") (.object 9) 2 (.normal x,device x) ∧
    printShape call (device x) 9 = some (.normal x,device x) :=
  ⟨Objects.set_iff.mpr rfl,Base.construct_iff.mp rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl⟩

end JsProof.Test262.FunctionNew
