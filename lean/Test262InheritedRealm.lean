import Test262InheritedRead
import Test262ConstructorCalls
import ObjectIsArray

/-! Intrinsic method references use the standard method table and
distinct function identities. This realm preserves the ordered subset of
prototype keys visible to the profile. The object created by new foo()
is ordinary even when the selected prototype is itself an Array. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

namespace JsProof.Test262.InheritedScripts
open Objects ArrayCallback CallbackScripts

def name : Method → String
  | .every => "every"
  | .filter => "filter"
  | .find => "find"
  | .findIndex => "findIndex"
  | .findLast => "findLast"
  | .findLastIndex => "findLastIndex"
  | .forEach => "forEach"
  | .map => "map"
  | .reduce => "reduce"
  | .reduceRight => "reduceRight"
  | .someOf => "some"

theorem named (m : Method) : CallbackScripts.Parser.method (name m) = some m := by
  cases m <;> rfl

theorem intrinsic (m : Method) : Constructors.Binds (Properties.standard "Array")
    ["Array","prototype",name m] ⟨["Array","prototype"],name m,name m,1⟩ := by
  cases m <;> rfl

def methods : List Method :=
  [.every,.filter,.find,.findIndex,.findLast,.findLastIndex,.forEach,
   .map,.reduce,.reduceRight,.someOf]

def methodId (m : Method) := SearchEffects.initial.nodes.length + methods.idxOf m
def key (m : Method) := Key.string (Assignments.ascii (name m))
def descriptor (m : Method) := Descriptor.data (.object (methodId m)) true false true
def methodSlot (m : Method) : Found := ⟨ArrayScripts.arrayProto,descriptor m⟩

def initial : Realm :=
  let base := SearchEffects.initial
  let proto := (base.node ArrayScripts.arrayProto).getD {}
  let props := methods.map fun m => (key m,descriptor m)
  let t := base.setNode ArrayScripts.arrayProto {proto with properties := proto.properties ++ props}
  {t with nodes := t.nodes ++ List.replicate methods.length (routine 1)}

def ctor := initial.nodes.length
def protoKey := Key.string (Assignments.ascii "prototype")
def ctorKey := Key.string (Assignments.ascii "constructor")

def declared : Realm :=
  let fn := (routine 0).put protoKey (.data (.object (ctor+1)) true false false)
  let (i,t) := initial.allocate fn
  let (_,u) := t.allocate
    {prototype := some ArrayScripts.objectProto,
     properties := [(ctorKey,.data (.object i) true false true)]}
  SearchEffects.bindName u "foo" (.object i)

theorem registered (m : Method) :
    search declared ArrayScripts.arrayProto (key m) 1 = some (some (methodSlot m)) ∧
      declared.node (methodId m) = some (routine 1) := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem constructor :
    SearchEffects.lookup declared "foo" = some (.object ctor) ∧
    search declared ctor protoKey 1 = some (some ⟨ctor,.data (.object (ctor+1)) true false false⟩) :=
  ⟨rfl,rfl⟩

def brands : Arrays.Brands CallbackScripts.State :=
  ⟨fun h i => ArrayScripts.isArray (SearchEffects.project h) i,fun _ _ => .ordinary⟩

def brand (h : Realm) (v : V) := Arrays.classify brands h v h.nodes.length

def noCalls : Calls CallbackScripts.State := fun _ _ _ h => (.typeError,h)

def replace (h : Realm) (p : ObjectId) :=
  Objects.set noCalls h ctor protoKey (.object p) (.object ctor) h.nodes.length

def lookupProto (h : Realm) :=
  Objects.get noCalls h ctor protoKey (.object ctor) h.nodes.length

def construct (h : Realm) (p : ObjectId) : Option Realm := do
  let (.normal true,t) ← replace h p | none
  let (.normal (.object actual),u) ← lookupProto t | none
  guard (p = actual)
  guard (brand u (.object actual) = some (.normal true))
  let (i,next) := u.allocate {prototype := some actual}
  guard (brand next (.object i) = some (.normal false))
  return SearchEffects.bindName next "f" (.object i)

def bootstrap (program : Program) : Option (Table × Realm) := do
  let (functions,h) ← instantiate [] declared (program.items.filterMap plain)
  let (.object p,t) ← program.prototype.eval h | none
  return (functions,← construct t p)

end JsProof.Test262.InheritedScripts
