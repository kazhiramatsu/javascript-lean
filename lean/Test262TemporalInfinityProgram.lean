import Test262TemporalInfinityProbe

/-!
The script binds one receiver, or one shared comparison operand, or
no fixture on the from path. Each loop executes one unobserved and
one observed case per argument position and overflow spelling.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

structure Program where
  site : Site
  binding : Option Fixture
  base : Option Bag
  computed : Bool
  keys : List Part
  overflow : List Text
  gregorian : Bool
  deriving Lean.ToExpr

/-- The Gregorian PlainMonthDay.toPlainDate call creates its own
era field directly. The other Gregorian cases copy a base object. -/
def Program.values (p : Program) := p.base.getD
  (if p.gregorian then [(.era,.text (ascii "ad"))] else [])

def Program.spread (p : Program) :=
  match p.site.op with
  | .withFields | .toPlainDate => false
  | _ => true

def Program.options (p : Program) :=
  decide (p.site.op = .fromString ∨ p.site.op = .withFields)

/-- In a Gregorian realm CalendarExtraFields adds era and eraYear
when year was requested. The calendar lookup precedes the sorted
fields. Conversion stops at eraYear, before hour, month and year. -/
def eraOrder (s : Site) : List Part :=
  if s.op = .toPlainDate then [.era,.eraYear,.year]
  else
    let fields := TemporalTypes.fields false s.family
    .calendar :: (if s.family = .yearMonth then [] else [.day]) ++
      [.era,.eraYear] ++ fields.filter (fun k => decide (k ≠ .day))

def Program.order (p : Program) :=
  if p.gregorian then eraOrder p.site
  else if p.site.op = .toPlainDate then
    if p.site.family = .yearMonth then [Part.day] else [.year]
  else TemporalTypes.order (decide (p.site.op = .withFields)) p.site.family

def Program.method (p : Program) :=
  match p.site.op with
  | .fromString | .compare | .equals | .since | .until | .withFields =>
    TemporalTypes.calendarOrTime p.site.family
  | .toPlainDate => decide (p.site.family = Family.monthDay ∨ p.site.family = Family.yearMonth)
  | _ => false

def Program.mode (p : Program) :=
  if p.site.op = .fromString then p.binding.isNone
  else TemporalInvalid.initialized p.site.family p.binding

def Program.variants (p : Program) : List (Option Text) :=
  if p.options then p.overflow.map some else [none]

def Program.fits (p : Program) :=
  decide (p.spread = p.base.isSome) &&
  TemporalTypes.admissible ((if p.gregorian then [.era,.calendar] else []) ++
    TemporalTypes.fields false p.site.family) p.values &&
  decide (p.options = !p.overflow.isEmpty)

def Program.bounded (p : Program) :=
  decide (p.keys.length ≤ Arrays.maxLength ∧ p.variants.length ≤ Arrays.maxLength ∧
    (p.computed = false → p.keys.length = 1))

def check (p : Program) :=
  p.site.target.admitted && p.method && p.mode && TemporalInvalid.prepared p.site p.binding &&
    p.fits && p.bounded && !p.keys.isEmpty && p.keys.all (fun k => reaches p.values k p.order)

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  method : p.method = true
  mode : p.mode = true
  initial : TemporalInvalid.prepared p.site p.binding = true
  fits : p.fits = true
  bounded : p.bounded = true
  many : p.keys.isEmpty = false
  all : ∀ k, k ∈ p.keys → reaches p.values k p.order = true

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨listed,method⟩,mode⟩,init⟩,fits⟩,bounded⟩,many⟩,all⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,method,mode,init,fits,bounded,many,(Values.checked_all _ _).mp all⟩

theorem Checked.nonempty {p : Program} (h : Checked p) : p.variants ≠ [] := by
  have fits := h.fits
  rw [Program.fits,Bool.and_eq_true,decide_eq_true_eq] at fits
  rw [Program.variants,fits.2]
  cases p.overflow <;> intro bad <;> cases bad

theorem Checked.init {p : Program} (h : Checked p) (need : p.site.op ≠ .fromString) :
    TemporalInvalid.initialized p.site.family p.binding = true := by
  have mode := h.mode
  rw [Program.mode,ite_eq_right need] at mode
  exact mode

structure Trial where
  observed : Bool
  second : Bool

def trials (s : Site) : List Trial :=
  if s.op = .compare then [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  else [⟨false,false⟩,⟨true,false⟩]

theorem trials_safe (s : Site) (a : Trial) (h : a ∈ trials s) :
    a.second = true → s.op = .compare := by
  rw [trials] at h
  split at h
  · intro; assumption
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> intro bad <;> cases bad

end JsProof.Test262.TemporalInfinity
