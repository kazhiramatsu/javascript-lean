import Test262DateRounding
import Test262DateFieldsCalendar

/-!
Keep every floating intermediate explicit. Multiplication by unit
constants precedes three left-associated sums. MakeDate performs a
separate rounded day product and final addition before TimeClip.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateRounding
open Values Objects.Dates
open Objects.Assign (bind_some_iff)
open ObjectBox (numeric)

def time (p : Parts) : Option Number := do
  let h ← numeric true (.ofInt p.hour) (.ofNat 3600000)
  let m ← numeric true (.ofInt p.minute) (.ofNat 60000)
  let hm ← numeric false h m
  let s ← numeric true (.ofInt p.second) (.ofNat 1000)
  let hms ← numeric false hm s
  numeric false hms (.ofInt p.ms)

def Time (p : Parts) (out : Number) :=
  ∃ h m hm s hms,
    Product (.ofInt p.hour) (.ofNat 3600000) h ∧
    Product (.ofInt p.minute) (.ofNat 60000) m ∧
    Addition h m hm ∧ Product (.ofInt p.second) (.ofNat 1000) s ∧
    Addition hm s hms ∧ Addition hms (.ofInt p.ms) out

theorem time_order {p x} (ok : time p = some x) : Time p x := by
  unfold time at ok
  obtain ⟨h,a,ok⟩ := bind_some_iff.mp ok
  obtain ⟨m,b,ok⟩ := bind_some_iff.mp ok
  obtain ⟨hm,c,ok⟩ := bind_some_iff.mp ok
  obtain ⟨s,d,ok⟩ := bind_some_iff.mp ok
  obtain ⟨hms,e,ok⟩ := bind_some_iff.mp ok
  exact ⟨h,m,hm,s,hms,product a,product b,addition c,product d,addition e,addition ok⟩

def clip : Epoch → Epoch
  | .invalid => .invalid
  | .finite n => Epoch.clip n

theorem clipped (x : Epoch) : (clip x).Valid := by
  cases x with
  | invalid => trivial
  | finite n => exact Epoch.clipped n

def safeDay (p : Parts) := decide (p.year.natAbs ≤ 10000 ∧ p.month.natAbs ≤ 1200)
  && exact p.day && exact (p.makeDay+1) && exact p.makeDay

def date (p : Parts) : Option Epoch := do
  guard (safeDay p)
  let tm ← time p
  let days ← numeric true (.ofInt p.makeDay) (.ofInt dayMs)
  let ms ← numeric false days tm
  let integer ← fromNumber ms
  return clip integer

structure Date (p : Parts) (e : Epoch) : Prop where
  exactDay : safeDay p = true
  computed : ∃ tm days ms v, Time p tm ∧ Product (.ofInt p.makeDay) (.ofInt dayMs) days ∧
    Addition days tm ms ∧ fromNumber ms = some v ∧ clip v = e
  valid : e.Valid

theorem date_order {p e} (ok : date p = some e) : Date p e := by
  unfold date at ok
  obtain ⟨_,safe,ok⟩ := bind_some_iff.mp ok
  obtain ⟨tm,t,ok⟩ := bind_some_iff.mp ok
  obtain ⟨days,d,ok⟩ := bind_some_iff.mp ok
  obtain ⟨ms,a,ok⟩ := bind_some_iff.mp ok
  obtain ⟨v,read,ok⟩ := bind_some_iff.mp ok
  cases ok
  have guard_ok : safeDay p = true := by
    cases hit : safeDay p with
    | true => rfl
    | false => rw [hit] at safe; cases safe
  exact ⟨guard_ok,⟨tm,days,ms,v,time_order t,product d,addition a,read,rfl⟩,clipped v⟩

end JsProof.Test262.DateRounding
