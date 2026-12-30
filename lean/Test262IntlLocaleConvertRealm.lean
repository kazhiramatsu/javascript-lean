import ObjectIntlLocaleConvert
import ObjectStringFactory
import Test262IntlConstructionRealm
import Test262SymbolIdentity
import Test262Reflexivity

/-!
Eight conversion scenarios share one realm, two distinct function/prototype pairs and eight different argument objects. The variable suffix contains all allocations from previous iterations. Calls retain the exact receiver, arguments and getter lookup order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.IntlLocaleConvert
open Values Objects


open IntlConstruction (ctor proto)
open GeneratorMeta (key)
open Conversion (toStringKey valueOfKey)

abbrev V := Objects.Value
inductive Event where
  | get (i : ObjectId) (k : Key)
  | call (f : ObjectId) (self : V) (args : List V)
  | asserted
  deriving DecidableEq, Repr

abbrev Trace := List Event
abbrev Memory := Heap Trace
def push (h : Memory) (e : Event) : Memory := { h with extra := e::h.extra }
def symbol := Symbols.Constant.toPrimitive.id
def primitiveKey := Key.symbol symbol
def hint : V := GeneratorMeta.str "string"
def plain : Object := {prototype := some 0}

inductive Trial where
  | exoticGet | exoticCall | textGet | textCall | missGet | missCall | skipGet | skipCall
  deriving DecidableEq, Lean.ToExpr, Repr

def trials : List Trial := [.exoticGet,.exoticCall,.textGet,.textCall,.missGet,.missCall,.skipGet,.skipCall]

def Trial.receiver : Trial → ObjectId
  | .exoticGet => 19
  | .exoticCall => 20
  | .textGet => 21
  | .textCall => 22
  | .missGet => 23
  | .missCall => 24
  | .skipGet => 25
  | .skipCall => 26

def custom := 11
def wrong := 13
def throwFn := 15
def wrongFn := 16
def objectFn := 17
def hintFn := 18
def keys : Strings.Factory.Keys := ⟨key "prototype",key "constructor"⟩
def base : Memory := ⟨(IntlConstruction.initial .locale).nodes,[]⟩
def first := (Strings.Factory.declare keys 0 base).2.2
def second := (Strings.Factory.declare keys 0 first).2.2

def getter (fn : ObjectId) := Descriptor.accessor (some fn) none true true
def method (fn : ObjectId) := Descriptor.fresh (.object fn)

def pair (first second : Descriptor) := (plain.put toStringKey first).put valueOfKey second

def Trial.literal : Trial → Object
  | .exoticGet => plain.put primitiveKey (getter throwFn)
  | .exoticCall => plain.put primitiveKey (method hintFn)
  | .textGet => pair (getter throwFn) (getter wrongFn)
  | .textCall => pair (method throwFn) (getter wrongFn)
  | .missGet => pair (.fresh .undef) (getter throwFn)
  | .missCall => pair (.fresh .undef) (method throwFn)
  | .skipGet => pair (method objectFn) (getter throwFn)
  | .skipCall => pair (method objectFn) (method throwFn)

def frame (tail : List Object) (past : Trace) : Memory :=
  ⟨second.nodes ++ ([{}, {}, {}, {}] : List Object) ++ trials.map Trial.literal ++ tail,past⟩

def reject : Calls Trace := fun _ _ _ h => (.typeError,h)
def properties : ConstructorRealm.Ops Trace := ⟨reject,fun _ => none,2⟩
def fallback : ConstructorRealm.Default := fun _ => proto
def beginAt (h : Memory) := (h.allocate (ConstructorRealm.instanceObject proto)).2

def raise (h : Memory) (fn : ObjectId) : Outcome Trace V :=
  match Strings.Factory.enter reject keys h fn with
  | some (i,t) => (.throwValue (.object i),t)
  | none => (.typeError,h)

def call : Calls Trace := fun f self args h =>
  let t := push h (.call f self args)
  match f,args with
  | 15,[] => raise t custom
  | 16,[] => raise t wrong
  | 17,[] =>
    let (i,u) := t.allocate plain
    (.normal (.object i),u)
  | 18,[s] => if s = hint then raise (push t .asserted) custom else (.typeError,t)
  | _,_ => (.typeError,t)

def conversion : Conversion.Operations Trace where
  get h i k := Objects.get call (push h (.get i k)) i k (.object i) 2
  callable _ fn := match fn with
    | .object 15 | .object 16 | .object 17 | .object 18 => true
    | _ => false
  call h fn self args := match fn with
    | .object i => some (call i self args h)
    | _ => none

def strings (codec : Strings.Codec) : Strings.Ops Trace :=
  ⟨codec,conversion,symbol,fun _ _ => none⟩

def Trial.events (x : Trial) : Trace :=
  let i := x.receiver
  let get := Event.get i
  let invoke := fun f => Event.call f (.object i) []
  .get i primitiveKey :: match x with
    | .exoticGet => [invoke throwFn]
    | .exoticCall => [.call hintFn (.object i) [hint],.asserted]
    | .textGet | .textCall => [get toStringKey,invoke throwFn]
    | .missGet | .missCall => [get toStringKey,get valueOfKey,invoke throwFn]
    | .skipGet | .skipCall => [get toStringKey,invoke objectFn,get valueOfKey,invoke throwFn]

def Trial.beforeError (x : Trial) (h : Memory) :=
  let t := {beginAt h with extra := x.events.reverse ++ h.extra}
  match x with
  | .skipGet | .skipCall => (t.allocate plain).2
  | _ => t

def Trial.error (x : Trial) (h : Memory) := (x.beforeError h).nodes.length
def Trial.after (x : Trial) (h : Memory) := ((x.beforeError h).allocate (Strings.Factory.instanceNode 12)).2

theorem converted (x : Trial) (tail : List Object) (past : Trace) :
    let h := frame tail past
    Conversion.Exotic.Converts conversion symbol (beginAt h) (some .string)
      (.object x.receiver) (.throwValue (.object (x.error h)),x.after h) := by
  intro h
  apply Conversion.Exotic.run_iff.mp
  cases x <;> rfl

end JsProof.Test262.IntlLocaleConvert
