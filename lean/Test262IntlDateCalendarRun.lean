import Test262IntlDateCalendarStrings
import ObjectIntlDateCalendarCalls
import Test262IntlDateKindRealm

/-!
Source-bound families at the actual method and assertion sites. A successful withCalendar is required before the failing format call. Reuse the post-error heap for the second assertion. The alternative Japanese formatter reaches the continuation, including when the two argument calendar tags differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCalendar
open Values Objects


open Intl.DateCalendar (State Calendar CalendarError japanese gregory iso)
open Temporal (Family)
open Temporal.ISO (Reading)
open Temporal.CalendarId (Host)
open IntlDateKind (brand)

def error := 25
def proto := Intl.DateKind.index
def initial (parts : Bool) : State Nat :=
  ⟨⟨((IntlDateKind.heap parts 0).allocate {}).2,fun _ => none,IntlDateKind.primitive⟩,fun _ => iso⟩

open Intl.Options (field)
open IntlBrand (r plain)
open IntlUnboundMethods (tagged)

def Lookup (parts : Bool) (s : State Nat) :=
  ∀ call, Get call s.world.heap 11 (field (IntlDateKind.method parts)) (.object 11) 2
    (.normal (.object r.function),s.world.heap)

theorem firstLookup (parts : Bool) : Lookup parts (initial parts) := by
  intro call
  refine ⟨_,.parent (o:=tagged) rfl rfl rfl
    (.own (o:=plain.put (field (IntlDateKind.method parts)) (IntlBrand.method r.function)) ?_
      (Object.own_put ..)),.data⟩
  cases parts <;> rfl

theorem secondLookup (parts : Bool) (l m : Reading) :
    Lookup parts (((initial parts).changed proto l m).error error) := by
  intro call
  refine ⟨_,.parent (o:=tagged) rfl rfl rfl
    (.own (o:=plain.put (field (IntlDateKind.method parts)) (IntlBrand.method r.function)) ?_
      (Object.own_put ..)),.data⟩
  cases parts <;> rfl

def Label (host : Host) (s : State Nat)
    (l r : Reading) : Prop :=
  Intl.DateCalendar.Changed host (s.pair proto l r) proto (s.from proto l).fresh r.payload iso

structure Failure (s : State Nat) (a : Family) (p : Program) (l r : Reading) (host : Host)
    (active : Text) : Prop where
  arguments : Calendar s proto a p.first p.second l r
  changed : Label host s l r
  thrown : CalendarError (s.changed proto l r) s.fresh (s.pair proto l r).fresh 11 brand active error
  other : ∀ (A : Type) (ops : Strings.Ops Nat) (k : Intl.DateCalendar.Next Nat A),
    let t := s.changed proto l r
    Intl.DateKind.run brand t.world.slots ops t.world.heap (.object 11) (.object s.fresh)
      (.object (s.pair proto l r).fresh) (Intl.DateCalendar.prepare japanese t error k) =
      k (Intl.DateCalendar.result l.payload) (Intl.DateCalendar.result r.payload) t.world.heap

variable {p : Program}

theorem setup (s : State Nat) {a} (kind : a = Family.date ∨ a = .dateTime)
    (ok : Matched p a a) {host : Host} (yes : host.has japanese = true)
    {active} (other : japanese ≠ active) : ∃ l r, Failure s a p l r host active := by
  obtain ⟨l,r,x,y⟩ := ok
  have c := Intl.DateCalendar.calendar s proto kind x y
  refine ⟨l,r,c,c.label host yes,c.mixed rfl other error,?_⟩
  intro A ops k
  exact Intl.DateCalendar.compatible c.kept c.replaced (x.brand.trans y.brand.symm) c.plain rfl ops k

def CalendarChecks (p : Program) :=
  ∀ (host : Host), host.has japanese = true →
    ∀ active, japanese ≠ active →
    ∃ a b c d,
      Failure (initial p.parts) .dateTime p a b host active ∧
      Lookup p.parts (((initial p.parts).changed proto a b).error error) ∧
      Failure (((initial p.parts).changed proto a b).error error) .date p c d host active

def KindCheck (p : Program) : Prop :=
  let s := initial p.parts
  ∃ l r, Intl.DateCalendar.Pair s proto .instant .dateTime p.first p.second l r ∧
    ∀ ops, let t := s.pair proto l r
           Intl.DateKind.Rejects brand t.world.slots ops t.world.heap (.object 11)
             (.object s.fresh) (.object (s.from proto l).fresh) t.world.heap

structure Passed (p : Program) : Prop where
  construction : IntlDateKind.Constructed p.parts .count
  dispatch : Lookup p.parts (initial p.parts)
  fields : shape p.first = true ∧ shape p.second = true
  claims : if p.mismatch then KindCheck p else CalendarChecks p

theorem verified (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨IntlDateKind.constructed ..,firstLookup _,ok.1,?_⟩
  have decision := ok.2
  cases h : p.mismatch with
  | true =>
    rw [h] at decision
    obtain ⟨l,r,x,y⟩ := matched (p:=p) (a:=.instant) (b:=.dateTime) decision
    have args := Intl.DateCalendar.pair (initial p.parts) proto x y
    exact ⟨l,r,args,args.mismatch rfl⟩
  | false =>
    rw [h] at decision
    have both : inputs p .dateTime .dateTime = true ∧ inputs p .date .date = true :=
      Bool.and_eq_true_iff.mp decision
    intro host yes active different
    obtain ⟨l,r,first⟩ := setup (initial p.parts) (.inr rfl) (matched both.1) yes different
    obtain ⟨u,v,second⟩ := setup (((initial p.parts).changed proto l r).error error)
      (.inl rfl) (matched both.2) yes different
    exact ⟨l,r,u,v,first,secondLookup _ _ _,second⟩

end JsProof.Test262.IntlDateCalendar
