import ObjectFunctionGate
import Test262ConstructorCalls
import Test262BoundInvocationTerms

/-! A projection of the ordinary realm onto Function.prototype, its
methods, Function, a user constructor, an empty compiled function
and JSON. All three method entries resolve in the shared standard table. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionGate
open Objects
open Objects.FunctionGate (Method)
open DescriptorScripts (Store V normalObject root prototypeKey)

def entry (m : Method) : Test262.Properties.Method :=
  ⟨["Function","prototype"],m.name,m.name,m.arity⟩

theorem standard (m : Method) :
    Constructors.Binds (Test262.Properties.standard "Function")
      ["Function","prototype",m.name] (entry m) := by
  apply Constructors.lookup_iff.mp
  cases m <;> rfl

theorem not_constructor (m : Method) : ¬ Constructors.Constructible (.method (entry m)) :=
  Constructors.method_not_constructor _

def proto : ObjectId := 1
def functionId : ObjectId := 2
def methodId : Method → ObjectId
  | .call => 3
  | .apply => 4
  | .bind => 5
def factory : ObjectId := 6
def defaultProto : ObjectId := 7
def compiled : ObjectId := 8
def json : ObjectId := 9

def key (m : Method) : Key := .string (Assignments.ascii m.name)

def methodDescriptor (m : Method) (field : Test262.Properties.Field) :=
  (Test262.Properties.Site.mk (entry m) field).descriptor (methodId m)

def methodNode (m : Method) : Object :=
  { prototype := some proto
    properties := [(.string (Assignments.ascii "name"),methodDescriptor m .name),
      (Assign.lengthKey,methodDescriptor m .length)] }

def methodPair (m : Method) := (key m,methodDescriptor m .method)

def functionProto : Object :=
  { prototype := some root
    properties := [methodPair .call,methodPair .apply,methodPair .bind] }

def functionWith (id : ObjectId) (writable : Bool) : Object :=
  { prototype := some proto
    properties := [(prototypeKey,.data (.object id) writable false false)] }

def initial : Store :=
  ⟨[{},functionProto,functionWith proto false,methodNode .call,methodNode .apply,
    methodNode .bind,functionWith defaultProto true,normalObject,
    { prototype := some proto },normalObject],{}⟩

def active (_ : Store) (i : ObjectId) : Bool :=
  (1 ≤ i && i ≤ factory) || i == compiled

theorem method_callable (m : Method) (h : Store) : active h (methodId m) = true := by
  cases m <;> rfl

theorem instance_not_callable {i : ObjectId} (allocated : initial.nodes.length ≤ i) (h : Store) :
    active h i = false := by
  have gt : factory < i := Nat.lt_of_lt_of_le (by decide) allocated
  have later : compiled < i := Nat.lt_of_lt_of_le (by decide) allocated
  have no : (i == compiled) = false := by
    cases yes : (i == compiled) with
    | false => rfl
    | true => exact False.elim ((Nat.ne_of_gt later) (Nat.eq_of_beq_eq_true yes))
  rw [active,no,decide_eq_false (Nat.not_le_of_gt gt),Bool.and_false]
  rfl

def read (h : Store) (i : ObjectId) (m : Method) := BoundInvocation.read h i (key m)

theorem resolves (m : Method) : read initial proto m = some (.object (methodId m)) := by
  cases m <;> rfl

theorem via_constructor (m : Method) :
    read initial functionId m = some (.object (methodId m)) := by
  cases m <;> rfl

theorem via_method (m : Method) :
    read initial (methodId m) .call = some (.object (methodId .call)) := by
  cases m <;> rfl

theorem absent (m : Method) : read initial json m = some .undef := by
  cases m <;> rfl

end JsProof.Test262.FunctionGate
