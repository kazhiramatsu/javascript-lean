import Test262CompoundArithmetic

/-!
The binary-expression realm extends the boxing store with function bodies.
The table of executable closures is private to the evaluator. Conversion
uses public property lookup, including inherited Object.prototype methods.
No source string or test name is consulted during invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

inductive Delivery where
  | value (v : V)
  | emptyObject
  | freshSymbol
  | boxed (v : V)
  | construct (name : String)
  | harnessError
  | emptyBody
  | receiver
  deriving Repr, Lean.ToExpr

structure Closure where
  throws : Bool
  result : Delivery
  update : Option (String × Text) := none
  source : Option Text := none
  deriving Repr, Lean.ToExpr

structure Call where
  target : ObjectId
  receiver : V
  args : List V
  deriving Repr, Lean.ToExpr

structure State extends ObjectBox.State where
  code : List (ObjectId × Closure) := []
  calls : List Call := []
  deriving Repr, Lean.ToExpr

abbrev World := Heap State

def project (h : World) : ObjectBox.World := ⟨h.nodes,h.extra.toState⟩

def restore (h : World) (u : ObjectBox.World) : World :=
  ⟨u.nodes,{ h.extra with toState := u.extra }⟩

theorem project_restore (h : World) (u : ObjectBox.World) : project (restore h u) = u := rfl

theorem restore_project (h : World) : restore h (project h) = h := rfl

def lookup (h : World) := ObjectBox.lookup (project h)

def put (h : World) (x : String) (v : V) :=
  restore h (ObjectBox.put (project h) x v)

def freshSymbol (h : World) : V × World :=
  let (value,t) := ObjectBox.freshSymbol (project h)
  (value,restore h t)

def applyObject (h : World) (mode : Boxing.Mode) (v : V) : Option (V × World) :=
  (ObjectBox.applyObject (project h) mode v).map fun (o,t) => (o,restore h t)

theorem applyObject_origin (ok : applyObject h mode v = some (o,t)) :
    ∃ u, ObjectBox.applyObject (project h) mode v = some (o,u) ∧ t = restore h u := by
  unfold applyObject at ok
  cases e : ObjectBox.applyObject (project h) mode v with
  | none => rw [e] at ok; cases ok
  | some p =>
    obtain ⟨a,u⟩ := p
    rw [e] at ok
    cases ok
    exact ⟨u,rfl,rfl⟩

def makeObject (h : World) (fields : List (Key × V)) : V × World :=
  let (v,u) := ObjectBox.literalObject (project h) fields
  (v,restore h u)

def generate (h : World) (body : Closure) : V × World :=
  let (v,u) := ObjectBox.generated (project h) .undef
  let t := restore h u
  (v,{t with extra := {t.extra with code := (h.nodes.length,body)::t.extra.code}})

def findBody (h : World) (id : ObjectId) :=
  (h.extra.code.find? fun p => p.1 == id).map Prod.snd

theorem generation (h : World) (body : Closure) :
    (generate h body).1 = .object h.nodes.length ∧
    findBody (generate h body).2 h.nodes.length = some body := by
  refine ⟨rfl,?_⟩
  change (match Nat.beq h.nodes.length h.nodes.length with
    | true => some (h.nodes.length,body)
    | false => (h.extra.code.find? fun p => p.1 == h.nodes.length)).map Prod.snd = _
  rw [Nat.beq_refl]
  rfl

def stringId := ObjectBox.initial.nodes.length
def functionStringId := stringId + 1

def initial : World :=
  let h := ObjectBox.initial
  let proto := (ObjectBox.prototype .ordinary).put Conversion.toStringKey
    (.data (.object stringId) true false true)
  let fnProto := (ObjectBox.prototype .function).put Conversion.toStringKey
    (.data (.object functionStringId) true false true)
  let ready := (h.setNode ObjectBox.Brand.ordinary.prototype proto).setNode
    ObjectBox.Brand.function.prototype fnProto
  let withObject := (ready.allocate (ObjectBox.functionObject 0)).2
  ⟨(withObject.allocate (ObjectBox.functionObject 0)).2.nodes,{ toState := { h.extra with symbols := Compound.arithmetic.symbol + 1 } }⟩

def callable (h : World) (id : ObjectId) : Bool :=
  id == stringId || id == functionStringId || ObjectBox.callable (project h) id

def typeOf (h : World) : V → V
  | .object id => str (if callable h id then "function" else "object")
  | v => ObjectBox.typeof (project h) v

theorem inherited_method :
    ObjectBox.read (project initial) ObjectBox.Brand.ordinary.prototype
      Conversion.toStringKey = some (.object stringId) := rfl

end JsProof.Test262.BinaryScript
