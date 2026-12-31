import Test262TemporalRelativeCalendarRows

/-!
Each destructuring binds the actual calendar and description. Build the relative date before entering the assertion. The installed calendar value fails ToTemporalCalendarIdentifier in every host table, before any day, monthCode or year access.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalCalendar (Fields Given Locate Open)
def record (year day : Int) (month : Text) : Fields :=
  ⟨[(.day,.int day),(.monthCode,.text month),(.year,.int year)],false⟩

def Reject (calendar : V) (w : World S) (arg : V) (fault : Fault) :=
  Locate w calendar true arg ∧ ∀ env, TemporalCalendar.Failure env w true calendar fault

structure Line (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (a : Action) (i : ObjectId) (fields : Fields) (x : V) (w z : World S) : Prop where
  enter : ∃ calendar desc value t, Open w calendar (some desc) x ∧
    Given r w calendar (some fields) value t ∧
    Call strict r e fn a i i (Reject calendar) .type value t z

theorem line (strict : Bool) (h : Scope r e fn a w) (pair : Operands r w i i)
    (ok : a.checked = true) (fields : Fields) (value : Unpacked w x) :
    ∃ z, Line strict r e fn a i fields x w z ∧ w.extendsHeap z := by
  obtain ⟨calendar,desc,opened,invalid⟩ := value
  obtain ⟨v,t,made,wt,locate⟩ := TemporalCalendar.given r w calendar (some fields)
  have bad : ∀ u, t.extendsHeap u → Reject calendar u v .type :=
    fun u tu => ⟨locate u tu,fun _ => .wrong (invalid.later (World.append wt tu)).wrong⟩
  obtain ⟨z,caught,tz⟩ := TemporalRelativeShape.call (why := Reject calendar)
    strict (h.initial.keep wt) (pair.more wt) ok .type bad
  exact ⟨z,⟨_,_,_,_,opened,made,caught⟩,World.append wt tz⟩

structure Program where
  input : Input
  method : Method
  unit : Text
  entries : List Row
  year : Int
  monthCode : Text
  day : Int
  deriving Lean.ToExpr

def Program.action (p : Program) : Action := ⟨p.method,p.unit,.calendar⟩
def Program.fields (p : Program) := record p.year p.day p.monthCode

def check (p : Program) :=
  TemporalRelativeReject.prepared p.input && TemporalRelativeShape.pairOK p.method none &&
  p.action.checked && (Literal.integer p.year).safe && (Literal.integer p.day).safe &&
  nonempty p.entries

variable {p : Program}

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo)
    (fn : ObjectId) (w z : World S) :=
  p.method ≠ .compare ∧ ∃ i t, TemporalRelativeReject.Constructed strict r w p.input i t ∧
    (Literal.integer p.year).Exact ∧ (Literal.integer p.day).Exact ∧
    ForEach r p.entries (Line strict r e fn p.action i p.fields) t z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Scope r e fn p.action w → ∃ z, Executed strict p r e fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w h
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ctor,method⟩,good⟩,year⟩,day⟩,valid⟩ := ok
  obtain ⟨i,t,made,held,wt⟩ := TemporalRelativeReject.create strict h.initial.home ctor
  let step := Line (S := S) strict r e fn p.action i p.fields
  have all : ∀ x u, t.extendsHeap u → Unpacked u x → ∃ z, step x u z ∧ u.extendsHeap z := by
    intro x u tu data
    have receiver := held.more tu
    exact line strict (h.keep (World.append wt tu)) ⟨receiver,receiver⟩ good p.fields data
  obtain ⟨z,run,tz⟩ := each (h.keep wt) valid all
  have proto : p.method ≠ .compare := by intro eq;rw [eq] at method;cases method
  exact ⟨z,proto,i,t,made,Literal.exact_value year,Literal.exact_value day,run,World.append wt tz⟩

end JsProof.Test262.TemporalRelativeCalendar
