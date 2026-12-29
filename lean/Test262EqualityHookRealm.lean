import Test262BinaryEquality
import Test262SymbolData
import ObjectDefineOwn
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §§7.1.1, 7.3.10, 10.1.8.1, 10.1.9.2. Only the reached slots of Object.prototype and the function, error and wrapper prototypes are projected. The receiver has a single own well-known-symbol property. An accessor is called with no arguments. A method receives one hint. An arguments object with no formal parameters exposes its own data indices in both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

def symbol := Symbols.Constant.toPrimitive.id
def hookKey : Key := .symbol symbol
def target : V := .object 1
def function : V := .object 2
def error : Object := {prototype := some 3}
def blank : Object := {prototype := some 0}

theorem well_known (call : Objects.Calls Unit) :
    Objects.Get call Symbols.world (PrimitiveHome.address .current .symbol)
      (key "toPrimitive") (.object (PrimitiveHome.address .current .symbol)) 1
      (.normal (.symbol symbol),Symbols.world) :=
  Symbols.read_constant .current .toPrimitive call

inductive Body where
  | getter
  | throwing
  | record
  | relay
  | hint (expected : Text)
  deriving Lean.ToExpr

def Body.descriptor : Body → Descriptor
  | .getter => .accessor (some 2) none false false
  | _ => .fresh function

inductive Event where
  | getter (fn : ObjectId) (receiver : V) (args : List V)
  | invoke (receiver : V) (args : List V)
  | asserted (actual expected : V)

structure State where
  ret : V := .undef
  count : Nat := 0
  thisVal : V := .undef
  arguments : Option ObjectId := none
  trace : List Event := []
  data : List (ObjectId × V) := []

abbrev World := Heap State
abbrev Outcome := Objects.Outcome State V

def base : World := ⟨[{},blank,blank,blank,blank,blank],{}⟩

def start (body : Body) : World :=
  base.setNode 1 (blank.put hookKey body.descriptor)

def Rig (body : Body) (h : World) := Objects.search h 1 hookKey 1 =
  some (some ⟨1,body.descriptor⟩)

theorem ready (body : Body) : Rig body (start body) := by cases body <;> rfl

theorem method_assignment (call : Objects.Calls State) :
    Objects.Set call base 1 hookKey function target 2 (.normal true,start .relay) :=
  Objects.set_iff.mpr rfl

theorem setup_method (body : Body) (data : body.descriptor = .fresh function)
    (call : Objects.Calls State) :
    Objects.Set call base 1 hookKey function target 2 (.normal true,start body) := by
  rw [start,data]
  exact method_assignment call

theorem setup_getter :
    Objects.Properties.Applied blank hookKey {getter := some (some 2)}
      (blank.put hookKey Body.getter.descriptor) :=
  Objects.Properties.define_iff.mp rfl

def World.push (h : World) (event : Event) : World :=
  {h with extra.trace := h.extra.trace ++ [event]}

def fail (h : World) : Outcome :=
  let (id,t) := h.allocate error
  (.throwValue (.object id),t)

def getter : Objects.Calls State := fun id self args h =>
  fail (World.push h (.getter id self args))

def capture (h : World) (self : V) (args : List V) : World :=
  let props := [(key "length",Descriptor.data (num args.length) true false true)] ++
    args.zipIdx.map (fun pair => (Objects.Assign.indexKey pair.2,Descriptor.fresh pair.1))
  let (id,t) := h.allocate {blank with properties := props}
  {t with extra.count := h.extra.count+1, extra.thisVal := self, extra.arguments := some id}

def defaultArg : V := Objects.Conversion.Exotic.argument none

theorem spelling : defaultArg = str "default" := rfl

def method (body : Body) (h : World) (self : V) (args : List V) : Outcome :=
  let t := World.push h (.invoke self args)
  match body with
  | .getter | .throwing => fail t
  | .record => (.normal .undef,capture t self args)
  | .relay => (.normal t.extra.ret,t)
  | .hint expected =>
    let u := {t with extra.count := t.extra.count+1}
    let actual := args.headD Objects.Value.undef
    let v := World.push u (.asserted actual (.primitive (.text expected)))
    if actual = .primitive (.text expected) then (.normal (num 1),v) else fail v

def ops (body : Body) : Objects.Conversion.Operations State where
  get h i k := Objects.get getter h i k (.object i) 1
  callable _ fn := decide (fn = function)
  call h fn self args := if fn = function then some (method body h self args) else none

end JsProof.Test262.EqualityHook
