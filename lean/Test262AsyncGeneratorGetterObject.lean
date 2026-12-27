import Test262AsyncGeneratorGetterSyntax
import ObjectDefineProperty

/-!
A projection of the fresh realm onto the visible properties and prototype edges. Object 0 is the native promise, 1 its prototype, 2 the intrinsic constructor, 3 the getter and 4 the descriptor literal. The getter allocates Error object 5 at call time. It logs the actual function, receiver and arguments before throwing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
open Objects (Key)
open Objects.Properties (Field)

structure Access where
  function : Objects.ObjectId
  receiver : Objects.Value
  arguments : List Objects.Value
  deriving Repr, DecidableEq

abbrev Store := Objects.Heap (List Access)

def constructorKey := Key.string (ascii "constructor")
def messageKey := Key.string (ascii "message")

def native : Objects.Object := {prototype := some 1}

def proto : Objects.Object :=
  {properties := [(constructorKey,.data (.object 2) true false true)]}

def attributes : Objects.Object :=
  {properties := [(Field.getter.key,.fresh (.object 3))]}

def initial : Store :=
  ⟨[native,proto,{},{},attributes],[]⟩

def shadow : Objects.Object :=
  native.put constructorKey (.accessor (some 3) none false false)

def installed : Store := ⟨[shadow,proto,{},{},attributes],[]⟩

def exception (message : Text) : Objects.Object :=
  {properties := [(messageKey,.data (.primitive (.text message)) true false true)]}

def invoked (message : Text) : Store :=
  ⟨[shadow,proto,{},{},attributes,exception message],[⟨3,.object 0,[]⟩]⟩

def getter (message : Text) : Objects.Calls (List Access) := fun method receiver args h =>
  if method = 3 then
    let fresh := h.allocate (exception message)
    (.throwValue (.object fresh.1),
      {fresh.2 with extra := h.extra ++ [⟨method,receiver,args⟩]})
  else (.typeError,h)

def hooks (message : Text) : Objects.Properties.Hooks (List Access) :=
  ⟨getter message,fun _ id => id == 3⟩

def define (message : Text) :=
  Objects.Properties.defineProperty .object (hooks message) initial 1 (.object 0)
    constructorKey (.object 4)

def read (message : Text) (h : Store) :=
  Objects.get (getter message) h 0 constructorKey (.object 0) 2

def messageOf (message : Text) (h : Store) (id : Nat) :=
  Objects.get (getter message) h id messageKey (.object id) 1

def configure (message : Text) : Option Store := do
  let (.normal (.object 0),h) ← define message | none
  return h

def abrupt (message : Text) (h : Store) : Option (Nat × Store) := do
  let (.throwValue (.object id),t) ← read message h | none
  return (id,t)

def inspect (message : Text) (h : Store) (id : Nat) : Option (Text × Store) := do
  let (.normal (.primitive (.text text)),result) ← messageOf message h id | none
  return (text,result)

end JsProof.Test262.AsyncGeneratorGetter
