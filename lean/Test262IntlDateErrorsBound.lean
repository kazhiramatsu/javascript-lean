import Test262IntlDateErrorsParts
import ObjectIntlBound

/-!
The first format access allocates a function. A RangeError from
calling it does not evict that function or its captured receiver.
Later gets can reuse it in either optional legacy mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateErrors
open Values Objects


open IntlRangeErrors (Setup Term Failure)
open IntlRangeErrors.Scene (Store Clock Stable)
open Intl.Bound (State Fallback getter remember remembered)
open IntlConstruction (functionProto)

namespace Binding

def owner := Setup.date.receiver
def lift : State :=
  ⟨Setup.date.start.nodes,{instances:=fun i => if i = owner then some ⟨.date,none⟩ else none}⟩
def plain (s : State) : Store := ⟨s.nodes,()⟩
def raised (s : State) : State := ⟨(Failure.rangeError.after (plain s)).nodes,s.extra⟩
def function := (remember .date functionProto owner lift).1
def cached := (remember .date functionProto owner lift).2

structure Linked (s : State) : Prop where
  stored : s.extra.instances owner = some ⟨.date,some function⟩
  captures : s.extra.captures function = some (.date,owner)
  stable : Stable (plain s)

theorem linked : Linked cached :=
  ⟨(remembered .date functionProto owner lift).2.2.1,
    (remembered .date functionProto owner lift).2.2.2.1,
    Setup.date.prepared.stable.pushed {prototype:=some functionProto}⟩

theorem first (legacy : Bool) (other : Fallback) :
    getter .date functionProto legacy other (.object owner) lift =
      (.normal (.object function),cached) ∧ lift.node function = none :=
  ⟨Intl.Bound.first (i:=owner) (s:=.date) (h:=lift) rfl _ _ _,
    (remembered .date functionProto owner lift).1⟩

variable {s : State}

theorem Linked.after (has : Linked s) : Linked (raised s) :=
  ⟨has.stored,has.captures,Failure.rangeError.stable has.stable⟩

theorem Linked.reuse (has : Linked s) (legacy : Bool) (other : Fallback) :
    getter .date functionProto legacy other (.object owner) s = (.normal (.object function),s) :=
  Intl.Bound.reused has.stored ..

def term (n : Number) := Term.literal (.number n)

def check (n : Number) :=
  (NumberText.render n).isSome && decide (expect (term n) = some .rangeError)

structure Applied (clock : Clock) (n : Number) (s : State) : Prop where
  remembered : Linked s
  receiver : s.extra.captures function = some (.date,owner)
  message : ∃ t, NumberText.render n = some t ∧
    NumericText.toNumber t = some (NumberText.canonical n)
  fault : Caught clock (plain s) (term n) .rangeError
  next : Linked (raised s)

theorem applied (clock : Clock) (has : Linked s) {n} (ok : check n = true) : Applied clock n s := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨has,has.captures,?_,fun _ k =>
    before clock has.stable (of_decide_eq_true ok.2) k,has.after⟩
  cases eq : NumberText.render n with
  | none => rw [eq] at ok; cases ok.1
  | some text => exact ⟨text,rfl,NumberText.roundtrip eq⟩

inductive Walk (clock : Clock) (legacy : Bool) (other : Fallback) :
    State → List Number → State → Prop where
  | done : Walk clock legacy other origin [] origin
  | step : getter .date functionProto legacy other (.object owner) origin =
      (.normal (.object function),t) →
      Applied clock n t → Walk clock legacy other (raised t) ns u →
      Walk clock legacy other origin (n::ns) u

variable (clock : Clock) (legacy : Bool) (other : Fallback)
theorem tail {ns} (has : Linked s) (ok : List.all ns check = true) :
    ∃ u, Walk clock legacy other s ns u ∧ Linked u := by
  induction ns generalizing s with
  | nil => exact ⟨s,.done,has⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,ran,final⟩ := ih has.after ok.2
    exact ⟨u,.step (has.reuse legacy other) (applied clock has ok.1) ran,final⟩

theorem run {ns} (nonempty : List.isEmpty ns = false) (ok : List.all ns check = true) :
    ∃ u, Walk clock legacy other lift ns u ∧ Linked u := by
  cases ns with
  | nil => cases nonempty
  | cons x xs =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,ran,final⟩ := tail clock legacy other linked.after ok.2
    exact ⟨u,.step (first legacy other).1 (applied clock linked ok.1) ran,final⟩
end Binding
end JsProof.Test262.IntlDateErrors
