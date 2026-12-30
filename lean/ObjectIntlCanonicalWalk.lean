import ObjectIntlCanonicalList
import ObjectOutcomeTrace

/-!
CanonicalizeLocaleList captures length once. Every HasProperty,
Get and ToString uses the latest heap. Only the proved invalidity
predicate can generate a RangeError. A tag outside the admitted
normalization grammar leaves the partial machine unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
open Outcome (after)
open ArraySearch (toLength truncate toObject)

structure Ops (S : Type) where
  indexed : ArraySearch.Ops S
  strings : Strings.Ops S
  locale : Heap S → ObjectId → Option Text
  arrayProto : ObjectId
  rangeProto : ObjectId

variable {S : Type}

def range (ops : Ops S) (h : Heap S) : Outcome S Tags :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some ops.rangeProto}).2)

def record (ops : Ops S) (seen : Tags) (tag : Text) (h : Heap S) :
    Option (Outcome S Tags) := do
  if Locales.malformed tag then return range ops h
  let c ← canonical tag
  return (.normal (add seen c),h)

def slot (ops : Ops S) (h : Heap S) : Value → Option Text
  | .object i => ops.locale h i
  | _ => none

def render (ops : Ops S) (h : Heap S) (v : Value) : Option (Outcome S Text) :=
  if Locales.excluded v then some (.typeError,h)
  else match slot ops h v with
    | some t => some (.normal t,h)
    | none => Strings.toText ops.strings h v

def read (ops : Ops S) (h : Heap S) (i k : Nat) (seen : Tags) :=
  after (ops.indexed.get h i (Assign.indexKey k)) fun value t =>
    after (render ops t value) (record ops seen)

def item (ops : Ops S) (h : Heap S) (i k : Nat) (seen : Tags) :=
  after (ops.indexed.has h i (Assign.indexKey k)) fun present u =>
    if present then read ops u i k seen else some (.normal seen,u)

def walk (ops : Ops S) (i : ObjectId) :
    Nat → Nat → Tags → Heap S → Option (Outcome S Tags)
  | 0,_,seen,h => some (.normal seen,h)
  | left+1,k,seen,h => after (item ops h i k seen) (walk ops i left (k+1))

def scan (ops : Ops S) (i : ObjectId) (h : Heap S) :=
  after (ops.indexed.get h i Assign.lengthKey) fun len t =>
    after (Strings.toNumber ops.strings t len) fun n u =>
      walk ops i (toLength (truncate n)) 0 [] u

def singleton (ops : Ops S) (h : Heap S) (v : Value) :=
  let (id,t) := h.allocate (ArrayCallback.Dense.buffer (some ops.arrayProto) [v])
  scan ops id t

def collectInput (ops : Ops S) (h : Heap S) (v : Value) : Option (Outcome S Tags) :=
  match v with
  | .primitive .undef => some (.normal [],h)
  | .primitive (.text _) => singleton ops h v
  | other =>
    if (slot ops h other).isSome then singleton ops h v
    else after (toObject ops.indexed h other) (scan ops)

def produce (proto : ObjectId) (tags : Tags) (h : Heap S) : Option (Outcome S Value) := do
  let result ← Arrays.literal (some proto) ((tags.map Locales.text).map some)
  let (id,t) := h.allocate result
  return (.normal (.object id),t)

def run (ops : Ops S) (h : Heap S) (_this v : Value) :=
  after (collectInput ops h v) (produce ops.arrayProto)

theorem unsupported {ops : Ops S} {h : Heap S} {seen tag}
    (unrecognized : canonical tag = none) (unknown : Locales.malformed tag = false) :
    record ops seen tag h = none := by rw [record,unknown]; exact unrecognized ▸ (by rfl)

theorem no_reentry (ops : Ops S) (h : Heap S) (self : Value) :
    run ops h self .undef = produce ops.arrayProto [] h := by rfl

end JsProof.Objects.Intl.Canonical
