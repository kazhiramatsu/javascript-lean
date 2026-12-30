import Test262TemporalShiftSeriesCompute

/-!
Use one namespace for both constructor families. For a duration receiver
the two uses of Duration must resolve to the same object. Both arithmetic
methods and the from methods coexist in the initial heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)

structure Host where
  base : Realm
  minus : ObjectId
  ctor : Family → ObjectId
  factory : Family → ObjectId

def Host.atOp (m : Host) (sub : Bool) : Realm :=
  {m.base with fn := if sub then m.minus else m.base.fn}

structure Api (m : Host) (g : Family) (w : World S) : Prop where
  root : ValueSlot w.heap m.base.root g.name (m.ctor g)
  proto : PrototypeSlot w.heap (m.ctor g) (m.base.prototype g)
  static : ValueSlot w.heap (m.ctor g) "from" (m.factory g)
  callable : m.base.calls (m.ctor g) = true ∧ m.base.calls (m.factory g) = true

structure Context (m : Host) (f : Family) (w : World S) : Prop where
  clean : Clean m.base w
  api : ∀ g, g = f ∨ g = .duration → Api m g w
  live : ∀ sub, Live (m.atOp sub) (site f sub) w
  primary : m.ctor f = m.base.ctor
  distinct : m.minus ≠ m.base.fn

variable {m : Host}

theorem Api.keep (api : Api m g w) (ext : w.extendsHeap t) : Api m g t :=
  ⟨TemporalBrand.keeps ext api.root,TemporalBrand.keeps ext api.proto,
   TemporalBrand.keeps ext api.static,api.callable⟩

theorem Context.keep (h : Context m f w) (ext : w.extendsHeap t) : Context m f t :=
  ⟨h.clean.preserved ext,fun _ family => (h.api _ family).keep ext,
    fun sub => (h.live sub).preserved ext,h.primary,h.distinct⟩

def Path (strict : Bool) (m : Host) (w : World S) (a : Init) :=
  match a with
  | .direct (.construct x) =>
    Resolved strict w.heap m.base.root (m.ctor x.family) (.ctor x.family.name)
  | _ =>
    Resolved strict w.heap m.base.root (m.factory a.family) (.method a.family.name false "from")

theorem Api.path (h : Api m a.family w) (strict : Bool) : Path strict m w a := by
  cases a with
  | direct s =>
    cases s with
    | construct => exact resolved strict (.ctor h.root)
    | fromISO => exact resolved strict (.method h.root h.static)
  | span | fields => exact resolved strict (.method h.root h.static)

end JsProof.Test262.TemporalShiftSeries
