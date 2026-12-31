import Test262IntlInvalidOptionsFrame
import Test262IntlLegacyRealm
import ObjectIntlStyleDigits

/-!
Use the same receiver and options heap for both constructor styles.
The callable case uses the Intl namespace as this. It has no NumberFormat
ancestor, so ChainNumberFormat cannot substitute another receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlStyleDigits
open Values Objects


open GeneratorMeta (Store V)
open IntlConstruction (root ctor proto calls ops)
open IntlInvalidOptions.Scene (strings)
open ArrayCallback.Dense (buffer)
open Objects.Intl.Options (ascii)

namespace Scene
open Objects.Intl
inductive Request where
  | callEmpty | newUS
  deriving Repr, Lean.ToExpr

def Request.argument : Request → V
  | .callEmpty => .object 16
  | .newUS => Locales.text (ascii "en-US")
def Request.tags : Request → Canonical.Tags
  | .callEmpty => []
  | .newUS => [ascii "en-US"]
def Request.target : Request → Option ObjectId
  | .callEmpty => none
  | .newUS => some ctor
def Request.receiver : Request → V
  | .callEmpty => .object root
  | .newUS => .undef

def lists := Canonical.plain calls strings 0 12
def start (opts : Object) : Store :=
  let h := (IntlLegacy.setup .number).setNode 0 {}
  ((h.allocate (buffer (some 0) [])).2.allocate opts).2
def fresh (opts : Object) := ((start opts).allocate (ConstructorRealm.instanceObject proto)).2
def stage (r : Request) (opts : Object) :=
  match r with
  | .callEmpty => fresh opts
  | .newUS => ((fresh opts).allocate (buffer (some 0) [r.argument])).2

def ordinary : Objects.Intl.Legacy.Ops Unit :=
  ⟨ctor,IntlLegacy.membership calls,13,fun h i k => Objects.get calls h i k (.object i) h.nodes.length⟩

theorem selected (opts : Object) : IntlConstruction.Selected .number (start opts) :=
  ⟨IntlConstruction.registered _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem allocated (opts : Object) :
    Intl.instanceAt (ops (start opts)) (fun _ => proto) ctor (start opts) =
      some (.normal 18,fresh opts) := by
  have hit := (selected opts).prototype
  have found : Get (ops (start opts)).calls (start opts) ctor ConstructorRealm.protoKey
      (.object ctor) (ops (start opts)).fuel (.normal (.object proto),start opts) := hit
  rw [Intl.instanceAt,ConstructorRealm.own_object found]
  rfl

theorem normalized (r : Request) (opts : Object) :
    Canonical.collectInput lists (fresh opts) r.argument = some (.normal r.tags,stage r opts) := by
  cases r with
  | callEmpty =>
    exact Canonical.dense (raw:=[]) (proto:=some 0) calls strings rfl (by decide) rfl
  | newUS =>
    exact Canonical.one (tag:=ascii "en-US") calls strings rfl

def beginCall (r : Request) (opts : Object) {A} (finish : Intl.Resolve.Continue Unit A) :=
  Intl.invoke .number ctor r.target r.receiver [r.argument,.object 17] (start opts)
    fun target _ _ h =>
      Outcome.after (Intl.instanceAt (ops h) (fun _ => proto) target h)
        (Intl.Resolve.start .number lists r.argument (.object 17) finish)

theorem invoked (r : Request) (opts : Object) {A} (finish : Intl.Resolve.Continue Unit A) :
    beginCall r opts finish = finish 18 r.tags (.object 17) (stage r opts) := by
  have init : beginCall r opts finish =
      Outcome.after (Intl.instanceAt (ops (start opts)) (fun _ => proto) ctor (start opts))
        (Intl.Resolve.start .number lists r.argument (.object 17) finish) :=
    by cases r <;> rfl
  rw [init,allocated]
  change Intl.Resolve.start .number lists r.argument (.object 17) finish 18 (fresh opts) = _
  rw [Intl.Resolve.start,normalized]
  rfl

theorem returned (r : Request) (opts : Object) (enabled : Bool) :
    Intl.Legacy.chain ordinary enabled r.target r.receiver 18 (stage r opts) =
      some (.normal (.object 18),stage r opts) := by
  cases r with
  | callEmpty => exact Intl.Legacy.unlinked (HasInstance.run_iff.mp rfl)
  | newUS => exact Intl.Legacy.constructed _ _ _ _ _ _

end Scene
end JsProof.Test262.IntlStyleDigits
