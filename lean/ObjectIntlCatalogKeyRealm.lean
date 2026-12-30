import ObjectIntlCatalog
import ObjectIntlRelativeCoercion
import ObjectArrayJoin
import ObjectArrayDenseForEach
import ObjectStringCreationBox
import Test262NumberText

/-!
ECMA-402 §8.3.2. Use the ordinary object, string wrapper, and
zero-length array paths for the two key-conversion programs. Inputs
are read from fresh unmodified realms. Prototypes are projected to
the methods relevant for ToPrimitive and join.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Keys
open Values (Number Text)
open Options (ascii)
open Conversion (toStringKey valueOfKey)
open ArrayCallback.Dense (base buffer)

def calendar := ascii "calendar"
def stringKey := Value.primitive (.text calendar)
def pi := Number.ofBits 0x400921fb54442d18

def codec : Strings.Codec where
  number := Test262.NumberText.render
  big n := if n < 0 then none else some (Test262.NumberText.digits n.natAbs)
  parse _ := none

def joinKey := Key.string (ascii "join")
def ctorKeys : Strings.Factory.Keys := ⟨.string (ascii "prototype"),.string (ascii "constructor")⟩
def arrayProto : Object := {prototype:=some 0, properties:=[
  (toStringKey,.data (.object 5) true false true),(joinKey,.data (.object 6) true false true)]}
def stringProto : Object := {prototype:=some 0, properties:=[
  (toStringKey,.data (.object 9) true false true)]}
def constructor : Object := {properties:=[(ctorKeys.prototype,.data (.object 8) false false false)]}

abbrev Memory := Heap Unit
def root : Memory := ⟨[Relative.proto,{},{},Relative.bare,
  arrayProto,{},{},buffer (some 4) [],stringProto,{},constructor,Relative.textField 12,{},{}],()⟩

def joinOps : ArrayJoin.Ops Unit := ⟨base Relative.reject,fun _ _ => none⟩
def wrapped := StringIndex.material 0 calendar (StringIndex.base (some 8) calendar)

def invoke (h : Memory) (fn self : Value) (args : List Value) :
    Option (Outcome Unit Value) := do
  guard (args = [])
  match fn,self with
  | .object 1,.object 3 => Tagging.run Relative.tag h self
  | .object 2,.object _ => return (.normal self,h)
  | .object 5,.object 7 =>
    let (.normal (.object 6),t) ← get Relative.reject h 7 joinKey self 3 | none
    let (.normal x,u) ← ArrayJoin.invoke joinOps t self .undef 0 | none
    return (.normal (.primitive (.text x)),u)
  | .object 9,.object i =>
    guard (i = 15)
    return (.normal stringKey,h)
  | .object 12,.object 11 => return (.normal stringKey,h)
  | _,_ => none

def convert : Conversion.Operations Unit where
  get h i k := get Relative.reject h i k (.object i) 3
  callable _ fn := match fn with
    | .object 1 | .object 2 | .object 5 | .object 6 | .object 9 | .object 12 => true
    | _ => false
  call := invoke

def ops : Strings.Ops Unit where
  codec := codec
  conversion := convert
  toPrimitive := 1
  isRegExp _ _ := none

def realm : Strings.Creation.Realm Unit :=
  ⟨ops,Relative.reject,ctorKeys,10,fun _ _ _ => ()⟩

def asText (h : Memory) (v : Value) := Strings.Coerced ops h v .string codec.asText

end JsProof.Objects.Intl.Catalogue.Keys
