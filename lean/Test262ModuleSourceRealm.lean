import Test262DataProbe
import Test262SymbolIdentity
import ObjectDefineOwn

/-!
The part of the pristine realm used by AbstractModuleSource tests.
The host exposes the intrinsic through $262. Only the opaque host
object carries [[ModuleSourceClassName]]. Inheritance alone cannot
supply the internal slot to either prototype object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRealm
open Objects Values
open GeneratorMeta (Store V str key num)

def objectProto := 0
def functionProto := 1
def abstractCtor := 2
def abstractProto := 3
def tagGetter := 4
def wasmCtor := 5
def wasmProto := 6
def moduleObject := 7
def host := 8
def global := 9

def tagKey := Key.symbol Symbols.Constant.toStringTag.id
def tagDescriptor := Descriptor.accessor (some tagGetter) none false true

def ctor : Object :=
  {prototype := some functionProto,properties := [
    (key "length", .data (num 0) false false true),
    (key "name", .data (str "AbstractModuleSource") false false true),
    (key "prototype", .data (.object abstractProto) false false false)]}

def proto : Object :=
  {prototype := some objectProto,properties := [
    (key "constructor", .data (.object abstractCtor) true false true),
    (tagKey,tagDescriptor)]}

def realm : Store := ⟨[
    {}, {prototype := some objectProto}, ctor, proto,
    {prototype := some functionProto}, {prototype := some abstractCtor},
    {prototype := some abstractProto}, {prototype := some wasmProto},
    {prototype := some objectProto,properties := [
      (key "AbstractModuleSource", .fresh (.object abstractCtor))]},
    {prototype := some objectProto}],()⟩

def className : V → V
  | .object i => if i = moduleObject then str "WebAssembly.Module" else .undef
  | _ => .undef

def callable (i : ObjectId) :=
  i == abstractCtor || i == tagGetter || i == wasmCtor || i == functionProto

def call : Calls Unit := fun fn self _ h =>
  if fn = tagGetter then (.normal (className self),h) else (.typeError,h)

def construct (newTarget : ObjectId) (args : List V) (h : Store) :=
  call abstractCtor (.object newTarget) args h

theorem never_constructs (target : ObjectId) (args : List V) (h : Store) :
    construct target args h = (.typeError,h) := rfl

theorem never_calls (self : V) (args : List V) (h : Store) :
    call abstractCtor self args h = (.typeError,h) := rfl

theorem branded (receiver : V) (args : List V) (h : Store) :
    call tagGetter receiver args h = (.normal (className receiver),h) := rfl

theorem brand_iff (receiver : V) :
    className receiver = str "WebAssembly.Module" ↔ receiver = .object moduleObject := by
  cases receiver with
  | object i =>
    rw [className]
    split
    next same => cases same; exact ⟨fun _ => rfl, fun _ => rfl⟩
    next diff => exact ⟨fun h => (by cases h), fun h => False.elim (diff (by cases h; rfl))⟩
  | primitive | symbol => exact ⟨fun h => (by cases h),fun h => by cases h⟩

def Parent (i j : ObjectId) := ∃ o, realm.node i = some o ∧ o.prototype = some j

theorem host_binding :
    Get call realm host (key "AbstractModuleSource") (.object host) 1
      (.normal (.object abstractCtor),realm) ∧ callable abstractCtor = true ∧
    get call realm global (key "AbstractModuleSource") (.object global) 2 =
      some (.normal .undef,realm) :=
  ⟨⟨_,.own (o:={prototype := some objectProto,properties :=
    [(key "AbstractModuleSource",.fresh (.object abstractCtor))]}) rfl rfl,.data⟩,rfl,rfl⟩

theorem inheritance :
    Parent abstractCtor functionProto ∧ Parent abstractProto objectProto ∧
    Parent wasmCtor abstractCtor ∧ Parent wasmProto abstractProto ∧ Parent moduleObject wasmProto :=
  ⟨⟨ctor,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨{prototype:=some abstractCtor},rfl,rfl⟩,
    ⟨{prototype:=some abstractProto},rfl,rfl⟩,⟨{prototype:=some wasmProto},rfl,rfl⟩⟩

theorem inherited_tag :
    get call realm moduleObject tagKey (.object moduleObject) 3 =
      some (.normal (str "WebAssembly.Module"),realm) ∧
    get call realm wasmProto tagKey (.object wasmProto) 2 =
      some (.normal .undef,realm) := ⟨rfl,rfl⟩

end JsProof.Test262.ModuleSourceRealm
