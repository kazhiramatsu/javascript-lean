import ObjectIntlRegion

/-!
The observable comparison is array equality for calendars
and hour cycles. For week information it compares firstDay and the
entire weekend in order. Lookup is determined before any of these
comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Region
open Values (Text)
open Info (Cycle Day fallback)

inductive Reply where
  | list (xs : List Text)
  | week (firstDay : Day) (weekend : List Day)
  deriving Repr, DecidableEq

def World.read (d : World) (s : ServicePart) (k : Key) : Reply :=
  match s with
  | .calendar => .list (fallback ((d.calendars k).getD []) (Options.ascii "gregory"))
  | .hours => .list (fallback (((d.cycles k).getD []).map Cycle.code) (Options.ascii "h23"))
  | .week => .week (d.weeks k).firstDay (d.weeks k).weekend

def World.query (d : World) (s : ServicePart) (x : Locale) := d.read s (d.choose s x)

theorem fixed (d : World) (s : ServicePart) (k : Key) :
    d.query s (.plain k.language (some k.region)) = d.read s k := rfl

structure Pair where
  subject : Locale
  reference : Key
  deriving Repr, Lean.ToExpr

def Pair.verified (s : ServicePart) (p : Pair) := decide (p.subject.request s = p.reference)

structure Equal (d : World) (s : ServicePart) (p : Pair) : Prop where
  selected : d.choose s p.subject = p.reference
  output : d.query s p.subject = d.query s (.plain p.reference.language (some p.reference.region))

theorem equal {d : World} {s : ServicePart} {p : Pair} (ok : Pair.verified s p = true)
    (present : Available d s p.subject) : Equal d s p := by
  have route := (lookup present).trans (of_decide_eq_true ok)
  exact ⟨route,congrArg (d.read s) route⟩

structure Candidate extends Pair where
  baseline : Locale
  deriving Repr, Lean.ToExpr

def Candidate.differs (d : World) (s : ServicePart) (c : Candidate) :=
  decide (d.query s c.baseline ≠ d.read s c.reference)

/-- Reject any invalid or inconsistent route before reading data.
The third Week subdivision candidate is syntactically a subdivision,
but the spelling afgh is not a CLDR Afghanistan subdivision. That
candidate can be skipped, and it may never be the selected row. -/
def Candidate.route (s : ServicePart) (c : Candidate) :=
  if s = .week ∧ !c.subject.valid then true else c.toPair.verified s

inductive Looked (d : World) (s : ServicePart) : List Candidate → Option Candidate → Prop where
  | endOf : Looked d s [] none
  | yes : c.differs d s = true → Looked d s (c::cs) (some c)
  | skip : c.differs d s = false → Looked d s cs result → Looked d s (c::cs) result

def search (d : World) (s : ServicePart) : List Candidate → Option Candidate
  | [] => none
  | c::cs => if c.differs d s then some c else search d s cs

theorem looked (d : World) (s : ServicePart) (cs : List Candidate) :
    Looked d s cs (search d s cs) := by
  induction cs with
  | nil => exact .endOf
  | cons c cs ih =>
    rw [search]
    cases different : c.differs d s with
    | false => exact .skip different ih
    | true => exact .yes different

theorem Looked.selected {d s cs c} (done : Looked d s cs (some c)) :
    c ∈ cs ∧ d.query s c.baseline ≠ d.read s c.reference := by
  induction cs with
  | nil => cases done
  | cons t ts ih =>
    cases done with
    | yes diff => exact ⟨.head _,of_decide_eq_true diff⟩
    | skip _ more =>
      have ok := ih more
      exact ⟨.tail _ ok.1,ok.2⟩

end JsProof.Objects.Intl.Region
