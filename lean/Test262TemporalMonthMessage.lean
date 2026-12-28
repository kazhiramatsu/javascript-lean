import Test262TemporalMonthCreation

/-!
The interpolation has to succeed even for a passing assertion. Use
the string hint, check the absence of Symbol.toPrimitive through the
whole chain and invoke toString on the original branded receiver. The
non-ISO year-month format includes its reference day.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (str)
open Conversion (toStringKey)
open CalendarMonth (day)

def pad (width n : Nat) :=
  let digits := Nat.toDigits 10 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

def isoYear (y : Int) :=
  if y < 0 then "-" ++ pad 6 y.natAbs
  else if y < 10000 then pad 4 y.natAbs else "+" ++ pad 6 y.natAbs

def format (p : Program) (d : Date) :=
  let civil := isoYear d.year ++ "-" ++ pad 2 d.month ++ "-" ++ pad 2 d.day
  let time := match p.kind with
    | .date | .yearMonth => ""
    | .dateTime => "T12:34:00"
    | .zoned => "T12:34:00+00:00[UTC]"
  civil ++ time ++ "[u-ca=" ++ p.calendar.name ++ "]"

def Program.message (p : Program) (y m : Nat) :=
  str (format p (dateAt (day p.calendar y (m-1))))

def display (r : Realm) (i : ObjectId) (v : Objects.Value)
    (call : Calls S) : Conversion.Operations S where
  get h base k := Objects.get call h base k (.object base) 3
  callable _ x := decide (x = .object r.printer)
  call h fn self args :=
    if fn = .object r.printer ∧ self = .object i ∧ args = [] then some (.normal v,h)
    else none

variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {y m n i : Nat} {strict : Bool}

def Message (r : Realm) (p : Program) (t : World S) (i : ObjectId) (y m : Nat) :=
  let out := p.message y m
  (∃ d, t.internal i = some (p.kind.make d) ∧ d.valid = true ∧
    d.epochDays = day p.calendar y (m-1) ∧ out = str (format p d)) ∧
  enter t.slots (.require p.kind.family) (.object i) [] t.heap
    (fun _ _ h => some (.normal out,h)) = some (.normal out,t.heap) ∧
  ∀ call, Conversion.Exotic.FromObject (display r i out call) 1 t.heap i
    (some .string) (.normal out,t.heap)

theorem message {strict : Bool} (live : Live r p w) (made : Construct strict r p y m n w i t) :
    Message r p t i y m := by
  obtain ⟨j,u,_,_,_,state⟩ := made.allocation
  obtain ⟨_,_,node,slot,brand,_⟩ := state
  rw [made.first.kind] at node brand
  let d := dateAt (day p.calendar y (m-1))
  have ok := made.first.localDay
  change dayOf (p.kind.make d) = _ at ok
  rw [local_day] at ok
  have enough := made.admissible
  simp only [CalendarMonth.valid,Bool.and_eq_true] at enough
  refine ⟨⟨d,slot,enough.2.1,Option.some.inj ok,rfl⟩,accepted brand _ _ _,?_⟩
  intro call
  obtain ⟨o,b,base,method,noExotic,link,root,miss,last⟩ := (live.keep made.preserved).display
  let ops := display r i (p.message y m) call
  have fallback : ops.get t.heap i (.symbol 1) = some (.normal .undef,t.heap) :=
    get_iff.mp ⟨_,.parent node rfl rfl (.parent base noExotic link (.missing root miss last)),.absent⟩
  have get : ops.get t.heap i toStringKey = some (.normal (.object r.printer),t.heap) :=
    get_iff.mp ⟨_,.parent node rfl rfl (.own base method),.data⟩
  have called : ops.call t.heap (.object r.printer) (.object i) [] =
      some (.normal (p.message y m),t.heap) := ite_eq_left ⟨rfl,rfl,rfl⟩
  exact .fallback fallback rfl (.immediate (.called get (by exact decide_eq_true rfl) called))

end JsProof.Test262.TemporalMonth
