import ObjectIntlLunarCompareMonth

/-!
Separate a presentation assumption (English field labels, arbitrary
intervening literals) from the actual consumer of the parts. Each
predicate runs on the dense result array and inspects the first hit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Temporal.Civil
open Values (Text Number)
open Options (ascii)
open NumberSpan (Item)

open LunarFields (find Search ordered)

def isYear (lunar : Bool) (p : Item) :=
  decide (p.kind = ascii "year") || (lunar && decide (p.kind = ascii "relatedYear"))

def isMonth (p : Item) := decide (p.kind = ascii "month")
def isDay (p : Item) := decide (p.kind = ascii "day")

structure Report where
  year : Int
  month : Month
  day : Option Nat
  deriving DecidableEq, Repr

def expected (lunar : Bool) (v : View) : Report :=
  if lunar then ⟨v.year,.named v.monthCode,v.day⟩ else
  ⟨(v.era.map Era.year).getD v.year,.ordinal v.month,v.day⟩

def extract (lunar hebrew : Bool) (ps : List Item) : Option Report := do
  let ys ← find (isYear lunar) ps
  let ms ← find isMonth ps
  let ds ← find isDay ps
  let y ← decimal ys
  let m ← month lunar hebrew ms
  let d ← decimal ds
  return ⟨.ofNat y,m,some d⟩

/-- The producer can choose other parts, e.g. an era name, and use
either zero padding or no padding. No equality involving extract is
assumed. Numeric strings and month codes are decoded independently. -/
structure Presented (l h : Bool) (ps : List Item) (r : Report) : Prop where
  small : ps.length ≤ Arrays.maxLength
  year : ∃ n ys, r.year = .ofNat n ∧ Digits n ys ∧ find (isYear l) ps = some ys
  month : ∃ ms, Labelled l h ms r.month ∧ find isMonth ps = some ms
  day : ∃ n ds, r.day = some n ∧ Digits n ds ∧ find isDay ps = some ds

structure Observed (l h : Bool) (ps : List Item) (r : Report) : Prop where
  year : ∃ n ys, r.year = .ofNat n ∧ Exact ys n ∧
    LunarFields.Search (TemporalWall.heap false ps) false (isYear l) 0 ps (some ys)
  month : ∃ ms, month l h ms = some r.month ∧
    LunarFields.Search (TemporalWall.heap false ps) false isMonth 0 ps (some ms)
  day : ∃ n ds, r.day = some n ∧ Exact ds n ∧
    LunarFields.Search (TemporalWall.heap false ps) false isDay 0 ps (some ds)
  complete : extract l h ps = some r

theorem observed {l h ps r} (ok : Presented l h ps r) : Observed l h ps r := by
  obtain ⟨y,ys,yr,yn,yp⟩ := ok.year
  obtain ⟨ms,mn,mp⟩ := ok.month
  obtain ⟨d,ds,dy,dn,dp⟩ := ok.day
  refine ⟨⟨_,_,yr,exactValue yn,?_⟩,⟨_,readMonth mn,?_⟩,⟨_,_,dy,exactValue dn,?_⟩,?_⟩
  · rw [←yp]; exact ordered _ _ ok.small
  · rw [←mp]; exact ordered _ _ ok.small
  · rw [←dp]; exact ordered _ _ ok.small
  · unfold extract
    rw [yp,mp,dp]
    change (decimal ys >>= fun y => month l h ms >>= fun m => decimal ds >>= fun d =>
      some (Report.mk (.ofNat y) m (some d))) = _
    rw [(exactValue yn).numeric,readMonth mn,(exactValue dn).numeric]
    change some (Report.mk (.ofNat y) r.month (some d)) = _
    rw [←yr,←dy]

def hebrew (s : System) := decide (s = .hebrew)

def display (l : Bool) (s : System) (y ms : Int) : Option Report :=
  (atUTC s y ms).map (expected l)

/-- The external renderer uses the same year plan as Temporal and
the same epoch day in UTC. The projection is computed by re-reading the
epoch with atUTC rather than using the original requested day. -/
def CalendarData (l : Bool) (s : System) (y ms : Int) (ps : List Item) :=
  ∃ r, display l s y ms = some r ∧ Presented l (hebrew s) ps r

theorem agreement {l s y m d v ps} (built : construct s y m d = some v)
    (data : CalendarData l s y (utc v) ps) :
    Converted s y m d v ∧ Observed l (hebrew s) ps (expected l (v.read s .date)) := by
  have rule := converted built
  obtain ⟨r,read,shown⟩ := data
  unfold display at read
  rw [rule.decoded] at read
  have eq : expected l (v.read s .date) = r := Option.some.inj read
  rw [eq]
  exact ⟨rule,observed shown⟩

end JsProof.Objects.Intl.LunarCompare
