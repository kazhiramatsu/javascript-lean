import ObjectIntlPrototype
import ObjectStringConversion

/-!
ECMA-402 §15.1.1. For object tags, allocation comes first. An existing Locale supplies its internal string directly. Otherwise ordinary ToString, including @@toPrimitive, runs before options. The continuation contains CoerceOptionsToObject and every later observable action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleConvert
open Values (Text)
open ConstructorRealm (Ops Default)
variable {S A : Type}

abbrev Next (S A : Type) := ObjectId → Text → List Value → Heap S → Option (Outcome S A)

def readTag (ops : Strings.Ops S) (locale : ObjectId → Option Text)
    (continueWith : Next S A) (i : ObjectId) (args : List Value) (h : Heap S) := do
  let .object tag :: rest := args | none
  match locale tag with
  | some s => continueWith i s rest h
  | none =>
    Outcome.after (Strings.toText ops h (.object tag))
      fun s t => continueWith i s rest t

def construct (op : Ops S) (fallback : Default) (ctor : ObjectId)
    (ops : Strings.Ops S) (locale : ObjectId → Option Text)
    (tag : ObjectId) (options : List Value) (h : Heap S) (continueWith : Next S A) :=
  Allocate.begin .locale ctor (some ctor) (.object tag :: options) h
    (Allocate.ordinary op) op fallback (readTag ops locale continueWith)

variable {op : Ops S} {fallback : Default} {ctor i tag : ObjectId} {h t u : Heap S}
    {ops : Strings.Ops S} {locale : ObjectId → Option Text}

theorem entered (first : instanceAt op fallback ctor h = some (.normal i,t))
    (options : List Value) (continueWith : Next S A) :
    construct op fallback ctor ops locale tag options h continueWith =
      readTag ops locale continueWith i (.object tag :: options) t := by
  rw [construct,Allocate.begin,invoked,Allocate.ordinary_agrees,first]
  rfl

theorem bypass {s : Text} (first : instanceAt op fallback ctor h = some (.normal i,t))
    (branded : locale tag = some s) (options) (continueWith : Next S A) :
    construct op fallback ctor ops locale tag options h continueWith =
      continueWith i s options t := by
  rw [entered first,readTag]
  rw [branded]

theorem abrupt {e : Value} (first : instanceAt op fallback ctor h = some (.normal i,t))
    (unbranded : locale tag = none)
    (poison : Conversion.Exotic.Converts ops.conversion ops.toPrimitive t (some .string)
      (.object tag) (.throwValue e,u)) (options) (continueWith : Next S A) :
    construct op fallback ctor ops locale tag options h continueWith =
      some (.throwValue e,u) := by
  have bad : Strings.toText ops t (.object tag) = some (.throwValue e,u) :=
    Strings.coerce_iff.mpr (.thrown poison)
  rw [entered first,readTag]
  rw [unbranded,bad]
  rfl

theorem success {s : Text} (first : instanceAt op fallback ctor h = some (.normal i,t))
    (unbranded : locale tag = none)
    (rendered : Strings.toText ops t (.object tag) = some (.normal s,u))
    (options) (continueWith : Next S A) :
    construct op fallback ctor ops locale tag options h continueWith =
      continueWith i s options u := by
  rw [entered first,readTag]
  rw [unbranded,rendered]
  rfl

end JsProof.Objects.Intl.LocaleConvert
