import ObjectIntlLunarMonthCivil
import ObjectIntlLunarMonthProjection
import ObjectIntlBindFields

/-!
Connect both finds and the value map to the same parts heap. A
cached format call recovers that instant by numeric Date conversion.
Its display and map-join use the same calendar pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarMonth
open Values (Text)
open Options (ascii field)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

open LunarFields (owns find)
open Bound (State create getter)
open ArrayJoin.Dense (array)

def options : Digits.Access.Entries :=
  [("year",textValue (ascii "numeric")),("month",textValue (ascii "long")),
   ("day",textValue (ascii "numeric"))]

def Row.items (r : Row) : List Value :=
  [textValue (ascii r.kind.system.name),LunarFields.number r.stamp.year,
   LunarFields.number r.stamp.month,LunarFields.number r.stamp.day,textValue r.expected]

def KeyFound (xs : List Item) (k : Text) :=
  ∃ s, LunarFields.Search (heap false xs) false (owns none k) 0 xs (some s)

def follows (xs : List Item) (label : Text) :=
  decide (xs.length ≤ Arrays.maxLength) && decide ((render xs).length ≤ 9007199254740991) &&
  (find (owns none (ascii "month")) xs).isSome && (find (owns none label) xs).isSome

def Row.valid (r : Row) :=
  decide (r.stamp.year ≤ 9999 ∧ r.stamp.month < 12 ∧ r.stamp.day ≤ 31) &&
  DatePrimitive.supported r.stamp.date &&
  match r.output with
  | some xs => follows xs r.expected
  | none => false

def renderer (r : Row) (_ : ObjectId) (ms : Int) : Text :=
  match (read r.kind ms).bind (partition r.kind) with
  | some xs => render xs
  | none => []

def Formatted (r : Row) (xs : List Item) : Prop := ∀ proto fn (h : State) active fb,
  let (owner,t) := create .date proto h
  ∃ f u, getter .date fn active fb (.object owner) t = (.normal (.object f),u) ∧
    ∀ codec p, DateCapture.invoke (renderer r) u f (.object owner) r.instant codec p =
      some (render xs)

theorem formatted {r : Row} {xs} (date : DatePrimitive.Built r.stamp.date)
    (ok : r.output = some xs) : Formatted r xs := by
  intro proto fn h active fb
  obtain ⟨f,u,ready,_,_,_,call,_⟩ := (DateCapture.shared proto fn h).2 active fb
  refine ⟨f,u,ready,fun codec p => ?_⟩
  rw [call _ r.instant date.valid]
  change some (match r.output with | some ys => render ys | none => []) = _
  rw [ok]

theorem found {xs : List Item} (small : xs.length ≤ Arrays.maxLength)
    {k} (ok : (find (owns none k) xs).isSome = true) :
    KeyFound xs k := by
  have scan := LunarFields.ordered (owns none k) false small
  cases eq : find (owns none k) xs with
  | some v => rw [eq] at scan;exact ⟨_,scan⟩
  | none => rw [eq] at ok;cases ok

structure Observed (r : Row) (xs : List Item) : Prop where
  destructured : ∀ {h : Heap Unit} {i}, BindPair.Chain h → h.node i = some (array id r.items) →
    BindFields.Destructured h i r.items
  settings : DateAccess.Visited options
  date : DatePrimitive.Built r.stamp.date
  converted : LunarCycle.Received r.instant
  result : r.output = some xs
  month : KeyFound xs (ascii "month")
  year : KeyFound xs r.expected
  formatted : Formatted r xs
  rebuilt : ∀ cb fn, ∃ t o, Rebuilt xs cb fn t o

theorem observed {r : Row} (yes : r.valid = true) : ∃ xs, Observed r xs := by
  rw [Row.valid,Bool.and_eq_true,Bool.and_eq_true] at yes
  have made := DatePrimitive.built yes.1.2
  cases h : r.output with
  | none => rw [h] at yes; cases yes.2
  | some xs =>
    have good : follows xs r.expected = true := by rw [h] at yes; exact yes.2
    rw [follows,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at good
    obtain ⟨⟨⟨small,room⟩,one⟩,two⟩ := good
    exact ⟨xs,fun a b => BindFields.bind a b (by change 5 ≤ Arrays.maxLength;decide),
      DateAccess.visited _,made,LunarCycle.received made.valid,h,found small one,found small two,
      formatted made h,rebuilt small room⟩

abbrev Program := List Row

def verify (rs : Program) :=
  decide (rs.length = 6) && rs.all Row.valid

inductive Loop : Program → Prop
  | nil : Loop []
  | next : Observed r xs → Loop rs → Loop (r::rs)

def Passed (rs : Program) := rs.length = 6 ∧ Loop rs

theorem verified {rs} (yes : verify rs = true) : Passed rs := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at yes
  refine ⟨yes.1,?_⟩
  have all := yes.2
  clear yes
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨_,check⟩ := observed all.1
    exact .next check (ih all.2)

end JsProof.Objects.Intl.LunarMonth
