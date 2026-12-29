import Test262TemporalResolution
import Test262NumericText
import ObjectTemporalNumberObserver
import ObjectTag
import ObjectStringConversion

/-!
The empty object first inherits valueOf, which returns the object.
The second method reads @@toStringTag and produces a non-numeric
string. The ordinary StringNumericLiteral parser then yields NaN.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}
open Objects.Conversion (valueOfKey toStringKey)

def base : Object where
  properties := [(valueOfKey,.data (.object 12) true false true),
    (toStringKey,.data (.object 13) true false true)]

def empty (r : Realm) : Object := { prototype := some r.objectProto }

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩

def ops (S : Type) (conv : Objects.Conversion.Operations S) : Strings.Ops S :=
  ⟨codec,conv,1,fun _ _ => none⟩

def inert : Calls S := fun _ _ _ h => (.typeError,h)

def plain (S : Type) : Objects.Conversion.Operations S where
  get h x k := Objects.get inert h x k (.object x) 2
  callable _ f := decide (f = .object 12 ∨ f = .object 13)
  call h f self args := do
    let (.object x,[]) := (self,args) | none
    if f = .object 12 then return (.normal self,h)
    guard (f = .object 13)
    let (.normal tag,t) ← Objects.get inert h x Tagging.tagKey self 2 | none
    return (.normal (Tagging.render (Tagging.builtin false {}) tag),t)

theorem missing {k : SymbolId} (root : w.heap.node r.objectProto = some base)
    (obj : w.heap.node i = some (empty r)) :
    Objects.get inert w.heap i (.symbol k) (.object i) 2 = some (.normal .undef,w.heap) :=
  get_iff.mp ⟨_,Search.parent obj rfl rfl (.missing root rfl rfl),.absent⟩

theorem fallback (root : w.heap.node r.objectProto = some base)
    (obj : w.heap.node i = some (empty r)) :
    Strings.toNumber (ops S (plain S)) w.heap (.object i) = some (.normal .nan,w.heap) := by
  have val : (plain S).get w.heap i valueOfKey = some (.normal (.object 12),w.heap) :=
    get_iff.mp ⟨_,Search.parent obj rfl rfl (.own root rfl),Objects.Read.data⟩
  have str : (plain S).get w.heap i toStringKey = some (.normal (.object 13),w.heap) :=
    get_iff.mp ⟨_,Search.parent obj rfl rfl (.own root rfl),Objects.Read.data⟩
  have text : (plain S).call w.heap (.object 13) (.object i) [] =
      some (.normal (.primitive (.text (ascii "[object Object]"))),w.heap) := by
    change (do
      let (.normal tag,t) ← Objects.get inert w.heap i (.symbol 0) (.object i) 2 | none
      return (.normal (Tagging.render (Tagging.builtin false {}) tag),t) : Option (Outcome S V)) = _
    rw [missing root obj]
    rfl
  have first : Objects.Conversion.Attempts (plain S) w.heap i valueOfKey
      (.normal none,w.heap) :=
    .called (out := (.normal (.object i),w.heap)) val rfl rfl
  have second := Objects.Conversion.Attempts.called str (by rfl) text
  have primitive : Objects.Conversion.Exotic.FromObject (plain S) 1 w.heap i (some .number)
      (.normal (.primitive (.text (ascii "[object Object]"))),w.heap) :=
    .fallback (method := .undef) (missing root obj) rfl (.fallback
      (second := (.normal (some (.primitive (.text (ascii "[object Object]")))),w.heap)) first second)
  exact Strings.coerce_iff.mpr
    (.value (x := .primitive (.text (ascii "[object Object]"))) primitive rfl)

end JsProof.Test262.TemporalCoercion
