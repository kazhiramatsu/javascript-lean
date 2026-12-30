import Test262IntlConstructionFacts
import ObjectIntlLanguage
import ObjectIntlFilterVisit
import ObjectIntlRelativeCoercion
import ObjectIntlOptions
import Test262IntlAPI

/-!
The lone locale request is a well-formed language and region tag.
Resolution may use any available locale. The independent fresh
options object has no prototype, all four reads yield undefined, and
only defaults reach the opaque locale-data selection.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (initial ctor proto classPrototype calls)
open Intl.Relative (receiver)
open Intl (Service)
open Intl.Options (ascii)
open ConstructorRealm (instanceObject)

inductive Method where
  | format | parts
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .format => "format"
  | .parts => "formatToParts"

def Method.id : Method → ObjectId
  | .format => 12
  | .parts => 13

def tag := ascii "en-US"
def methods (m : Method) : Properties.Method :=
  ⟨["Intl","RelativeTimeFormat","prototype"],m.name,m.name,2⟩

def holder :=
  ((classPrototype .relative).put (key "format") (.data (.object 12) true false true)).put
    (key "formatToParts") (.data (.object 13) true false true)
def before := (initial .relative).setNode proto holder
def made := (before.allocate (instanceObject proto)).2
def after := ((made.allocate (GeneratorMeta.fn 1 "format" 2)).2.allocate
  (GeneratorMeta.fn 1 "formatToParts" 2)).2
def branded := Intl.register (fun _ _ => false) receiver .relative
def initialized (h : Store) : Option (Outcome Unit V) := some (.normal (.object receiver),h)
def ready := (after.allocate {}).2

structure Available (m : Method) : Prop where
  listed : methods m ∈ IntlAPI.methods "RelativeTimeFormat"
  property : ∀ call, Get call after receiver (key m.name) (.object receiver) 2
      (.normal (.object m.id),after)
  function : after.node m.id = some (GeneratorMeta.fn 1 m.name 2)
  typeofMethod : IntrinsicType.typeOf (fun i => decide (i = 12 ∨ i = 13))
      (.object m.id) = str "function"

theorem available (m : Method) : Available m := by
  cases m with
  | format => exact ⟨.tail _ (.tail _ (.head _)),fun _ => get_iff.mpr rfl,rfl,rfl⟩
  | parts => exact ⟨.tail _ (.tail _ (.tail _ (.head _))),fun _ => get_iff.mpr rfl,rfl,rfl⟩

structure Created : Prop where
  selected : IntlConstruction.Selected .relative before
  simple : Intl.Language.parts tag = (ascii "en",[ascii "us"]) ∧
    Intl.Language.language (ascii "en") = true ∧ Intl.Language.region (ascii "us") = true
  origin : ConstructorRealm.Read (IntlConstruction.ops before) ctor (fun _ => proto)
    before (.normal proto,before)
  built : Intl.instanceAt (IntlConstruction.ops before) (fun _ => proto) ctor before =
    some (.normal receiver,made)
  fresh : before.node receiver = none
  parent : made.node receiver = some (instanceObject proto)
  coercion : ∀ ops, Intl.LocaleEntry.prepare ops after .undef = some (.normal 14,ready)
  noProto : ready.node 14 = some {}
  defaults : Intl.Options.inspect .relative calls 14 initialized (Intl.Options.keys .relative)
    ready = initialized ready
  brand : branded receiver "RelativeTimeFormat" = true
  methods : ∀ m, Available m

theorem created : Created := by
  exact ⟨IntlConstruction.selected rfl,⟨rfl,rfl,rfl⟩,ConstructorRealm.read_iff.mp rfl,
    rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,available⟩

end JsProof.Test262.IntlRelative
