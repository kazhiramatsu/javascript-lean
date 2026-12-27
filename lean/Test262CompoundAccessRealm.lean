import Test262CompoundAccessSyntax

/-!
Only the key object has an observable conversion method. Model a
returning method and a throwing method separately. For thrown objects
the harness reads the constructor identity through the prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

def ErrorKind.binding : ErrorKind → String
  | .dummy => "DummyError"
  | .harness => "Test262Error"

def initial : World :=
  let (dummy,h) := ObjectBox.generated ObjectBox.initial .undef
  let (helper,t) := ObjectBox.generated h .undef
  put (put t "DummyError" dummy) "Test262Error" helper

def raiseError (kind : ErrorKind) (h : World) : Option (Outcome State V) := do
  let .object ctor ← ObjectBox.lookup h kind.binding | none
  let .object proto ← ObjectBox.read h ctor (key "prototype") | none
  let (id,t) := h.allocate {prototype := some proto}
  return (.throwValue (.object id),t)

def Matches (expected : Expected) : Outcome State V → Prop
  | (.typeError,_) => expected = .typeError
  | (.throwValue (.object id),h) => expected = .dummy ∧
    ∃ ctor, ObjectBox.lookup h "DummyError" = some ctor ∧
      ObjectBox.read h id (key "constructor") = some ctor
  | _ => False

def matchError (expected : Expected) : Outcome State V → Option World
  | (.typeError,h) => match expected with | .typeError => some h | _ => none
  | (.throwValue (.object id),h) => do
    let .dummy := expected | none
    let wanted ← ObjectBox.lookup h "DummyError"
    let got ← ObjectBox.read h id (key "constructor")
    guard (decide (got = wanted))
    return h
  | _ => none

def increment (h : World) : Option (Outcome State V) := do
  let .primitive (.number x) ← ObjectBox.lookup h "count" | none
  let result := Value.primitive (.number (← Compound.ArithmeticNumber.sum x (.ofNat 1)))
  return (.normal result,put h "count" result)

inductive Method where
  | failed (error : ErrorKind)
  | counted (result : Text)
  deriving Repr

def method (fn receiver : V) (code : Method) (h : World) (target self : V)
    (args : List V) : Option (Outcome State V) := do
  guard (args.isEmpty && decide (target = fn) && decide (self = receiver))
  match code with
  | .failed error => raiseError error h
  | .counted result =>
    Objects.Compound.chain (increment h) fun _ t =>
      some (.normal (.primitive (.text result)),t)

def conversion (fn receiver : V) (code : Method) : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read h i k),h)
  callable h | .object i => ObjectBox.callable h i
             | _ => false
  call := method fn receiver code

def toKey (ops : Conversion.Operations State) (h : World) (v : V) :
    Option (Outcome State Key) :=
  Objects.Compound.chain (Conversion.Exotic.run ops 11 h (some .string) v) fun p t => do
    if let .symbol id := p then return (.normal (.symbol id),t)
    return (.normal (.string (← ObjectBox.text p)),t)

-- An accessor is outside this closed data graph. Throwing an unmatched
-- primitive ensures that an unexpected accessor cannot satisfy a check.
def hooks (ops : Conversion.Operations State) : Hooks State where
  realm := ObjectBox.realm
  calls _ _ _ h := (.throwValue .undef,h)
  toKey := toKey ops

def plain : Hooks State := hooks Compound.conversion

def makeProperty (h : World) (code : Method) : V × Hooks State × World :=
  let (fn,t) := ObjectBox.generated h .undef
  let (obj,u) := ObjectBox.literalObject t [(key "toString",fn)]
  (obj,hooks (conversion fn obj code),u)

def constant (v : V) : Expression State := fun h => some (.normal v,h)

def assignments (strict : Bool) (props : Hooks State) (base : V) (index rhs : Expression State) :=
  Objects.Compound.Property.actions props strict (constant base) index rhs
    (fun h op => Compound.calculate op h)

def Base.make (h : World) : Base → V × World
  | .null => (.primitive .null,h)
  | .undef => (.undef,h)
  | .object => ObjectBox.literalObject h []

def KeyExpression.make (h : World) : KeyExpression → Expression State × Hooks State × World
  | .call error => (raiseError error,plain,h)
  | .object error =>
    let (v,ops,t) := makeProperty h (.failed error)
    (constant v,ops,t)
end JsProof.Test262.CompoundAccess
