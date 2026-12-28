import Test262TemporalInfinity
import ObjectTemporalCalendarId

/-!
Separate a non-string calendar from an invalid calendar name.
In particular undefined would choose the ISO default, and an object
with an initialized calendar slot would bypass string handling.
An ordinary literal and a duration have no such internal slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

inductive Sample where
  | scalar (d : Datum)
  | symbol | empty | duration
  deriving Lean.ToExpr

def zero : TemporalConstruct.Input := ⟨.duration,[]⟩

def kind : Datum → Bool
  | .undef | .text _ => false
  | _ => true

def accepts (field : Bool) (f : Fault) : Sample → Bool
  | .scalar (.text s) => decide (f = .range) && !CalendarId.mayResolve field s
  | .scalar x => field && decide (f = .type) && kind x
  | _ => field && decide (f = .type)

inductive Wrong (w : World S) : V → Prop where
  | primitive {d} : kind d = true → Wrong w (.primitive d)
  | symbol {n} : Wrong w (.symbol n)
  | missing {i o} : w.heap.node i = some o → w.internal i = none → Wrong w (.object i)
  | duration {i o v} : w.heap.node i = some o → w.internal i = some v →
      v.family = .duration → Wrong w (.object i)

inductive Failure (env : CalendarId.Host) (w : World S) : Bool → V → Fault → Prop where
  | wrong {v} : Wrong w v → Failure env w true v .type
  | name {field s} : (¬ CalendarId.Accepts env field s) →
      Failure env w field (.primitive (.text s)) .range

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}

theorem Wrong.preserved (h : Wrong w x) (e : w.extendsHeap t) : Wrong t x := by
  cases h with
  | primitive p => exact .primitive p
  | symbol => exact .symbol
  | missing node slot => exact .missing (e.2 _ _ node).1 ((e.2 _ _ node).2.trans slot)
  | duration node slot fam => exact .duration (e.2 _ _ node).1 ((e.2 _ _ node).2.trans slot) fam

theorem Failure.preserved (h : Failure env w field x f) (e : w.extendsHeap t) :
    Failure env t field x f := by
  cases h with
  | wrong p => exact .wrong (p.preserved e)
  | name no => exact .name no

theorem Failure.unique {f' : Fault} (h : Failure env w field x f)
    (other : Failure env w field x f') : f = f' := by
  cases h with
  | wrong bad =>
    cases other with
    | wrong => rfl
    | name => cases bad with | primitive impossible => cases impossible
  | name =>
    cases other with
    | name => rfl
    | wrong bad => cases bad with | primitive impossible => cases impossible

inductive Make (r : Realm) (w : World S) : Sample → V → World S → Prop where
  | scalar {d} : Make r w (.scalar d) (.primitive d) w
  | symbol : Make r w .symbol (.symbol w.symbol) {w with symbol := w.symbol+1}
  | empty : Make r w .empty (.object w.heap.nodes.length) (w.push {prototype := some r.objectProto} none)
  | duration {i v} : TemporalInvalid.New r w zero i v → Make r w .duration (.object i) v

theorem make (r : Realm) (w : World S) (a : Sample) :
    ∃ x t, Make r w a x t ∧ w.extendsHeap t := by
  cases a with
  | scalar => exact ⟨_,_,.scalar,World.unchanged _⟩
  | symbol => exact ⟨_,_,.symbol,⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩⟩
  | empty => exact ⟨_,_,.empty,World.push_preserves _ _ _⟩
  | duration =>
    obtain ⟨i,t,fresh,_,e⟩ := TemporalInvalid.new_value r w (f := .duration) (x := zero) (by decide)
    exact ⟨_,_,.duration fresh,e⟩

end JsProof.Test262.TemporalCalendar
