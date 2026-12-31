import Test262DateDefaultRowsLaw

/-! Function bodies read only DS, the current freshly declared Date and a dictionary created in the same section. Only DS is captured by the nested functions. No object identity crosses a section boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

structure Section where
  localName : Option String
  table : Option Table
  rows : List Row
  deriving Lean.ToExpr

abbrev Program := List Section
def check (p : Program) := p.all fun x => x.rows.all (Row.check x.table)

inductive Completed (h : Host) (o : Origin) (b : Option Table) : List Row → Prop where
  | done : Completed h o b []
  | next {r : Row} : Created (context h b) o r.change →
      Observed h o r.change b r.probe →
      Completed h o b rest → Completed h o b (r::rest)

theorem completed {rs : List Row} {b} (ok : rs.all (Row.check b) = true)
    (h : Host) (o : Origin) : Completed h o b rs := by
  induction rs with
  | nil => exact .done
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (created _ _ _) (observed first h o) (ih tail)

def Prepared (h : Host) : Option Table → Prop
  | none => True
  | some b => ∀ call, Set call (initialBook b) 19 (stampKey h) (num b.stampValue) (.object 19) 2
      (.normal true,(start (context h (some b))).heap)

inductive Sections (h : Host) (o : Origin) : Program → Prop where
  | done : Sections h o []
  | next {x : Section} : Prepared h x.table → Completed h o x.table x.rows →
      Sections h o rest → Sections h o (x::rest)

theorem sections {p} (ok : check p = true) (h : Host) (o : Origin) : Sections h o p := by
  induction p with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    refine .next ?_ (completed head h o) (ih tail)
    cases x.table with
    | none => trivial
    | some b => exact stored h b

structure AllTests (h : Host) (o : Origin) (p : Program) : Prop where
  entered : DatePeerCopy.bound initial o
  baseline : Created (bare h) o .none
  resolved : ∀ call, Get call (area (bare h) o .none) 20 toStringKey self 2
    (.normal (.object (o.root+5)),area (bare h) o .none)
  ds : Display.Steps .full h.zone (makeDate (bare h) o) self
    (.normal h.text,area (bare h) o .none)
  checked : Sections h o p

theorem allTests {p} (ok : check p = true) (h : Host) (o : Origin) : AllTests h o p := by
  obtain ⟨lookup,render⟩ := pristine (bare h) o
  refine ⟨?_,created _ _ _,lookup,render,sections ok h o⟩
  cases o <;> exact ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

structure Verified (p : Program) : Prop where
  prototypes : Origin.home.proto ≠ Origin.peer.proto
  constructors : Origin.home.root ≠ Origin.peer.root
  runs : ∀ native foreign : Host, AllTests native .home p ∧ AllTests foreign .peer p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨DatePeerCopy.independent.1,DatePeerCopy.independent.2.1,
    fun native foreign => ⟨allTests ok native .home,allTests ok foreign .peer⟩⟩

end JsProof.Test262.DateDefaultRows
