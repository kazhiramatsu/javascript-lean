import Test262TemporalCalendarOrderSource

/-!
Materialize the reference date from a constructor or from a string. In the string case GetOptionsObject creates an isolated object and the overflow lookup is absent. The two paths allocate the same kind of branded result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}

inductive Init (strict : Bool) (r : Realm) (w : World S) (p : Date) :
    Source → World S → Prop where
  | construct {arg owner} :
      TemporalBuiltin.Resolved strict w.heap r.root owner (.ctor "PlainDate") →
      r.calls owner = true → TemporalRound.Converted arg (datePoint p) →
      Init strict r w p (.construct arg) w
  | fromString {s : Text} {reader j : ObjectId} {t : World S} :
      TemporalBuiltin.Resolved strict w.heap r.root reader (.method "PlainDate" false "from") →
      r.calls reader = true → ISO.Parsed .date s ⟨.date p,.utc⟩ →
      w.heap.node j = none → j = w.heap.nodes.length → t = w.push {} none →
      Seen t j .absent .overflow → Bag.absent.lookup .overflow = .undef →
      Init strict r w p (.fromString s) t

structure Built (strict : Bool) (r : Realm) (w : World S) (src : Source)
    (p : Date) (i : ObjectId) (z : World S) : Prop where
  start : ∃ t, Init strict r w p src t ∧ Created r t (datePoint p) i z
  held : Held r z (datePoint p) i

theorem build {src} (strict : Bool) (h : Ready r e fn w) (st : readDate src = some day) :
    ∃ i z, Built strict r w src day i z ∧ w.extendsHeap z := by
  obtain ⟨ctor,reader,base,_,method,construct,callable⟩ := h.date
  cases meaning st with
  | build input =>
    obtain ⟨i,z,created,held,ext⟩ := TemporalRound.create (p := datePoint day) r w input.valid
    exact ⟨_,_,⟨⟨w,.construct (TemporalBuiltin.resolved strict (.ctor base)) construct input,
      created⟩,held⟩,ext⟩
  | parse input =>
    obtain ⟨fresh,node,_,wt⟩ := World.push_state w {} none
    let t := w.push {} none
    have read : Seen t w.heap.nodes.length .absent .overflow :=
      fun _ => ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩
    obtain ⟨i,z,made,held,ext⟩ := TemporalRound.create (p := datePoint day) r t input.valid
    exact ⟨_,_,⟨⟨t,.fromString (TemporalBuiltin.resolved strict (.method base method))
      callable input fresh rfl rfl read rfl,made⟩,held⟩,World.append wt ext⟩

inductive Reference where
  | localDate
  | inline (src : Source)
  deriving Lean.ToExpr

def Reference.evaluate (bound : Option Date) : Reference → Option Date
  | .localDate => bound
  | .inline src => readDate src

def Available (r : Realm) (w : World S) (bound : Option Date) (localId : Option ObjectId) :=
  match bound,localId with
  | none,none => True
  | some p,some i => Held r w (datePoint p) i
  | _,_ => False

variable {bound : Option Date} {varId : Option ObjectId}

theorem Available.more (h : Available r w bound varId) (ext : w.extendsHeap z) :
    Available r z bound varId := by
  cases bound <;> cases varId <;> first | exact h | exact Held.more h ext

end JsProof.Test262.TemporalCalendarOrder
