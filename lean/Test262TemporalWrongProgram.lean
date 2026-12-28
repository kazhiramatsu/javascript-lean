import Test262TemporalWrongOptions

/-!
Two separate argument tables. Only a static from operation can have
a no-argument assertion or a second loop over overflow options.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

structure Group where
  rows : List Row
  attempts : List Attempt
  withOptions : Bool
  deriving Lean.ToExpr

structure Program where
  site : Site
  binding : Option Fixture
  path : Route
  initial : Bool
  first : Group
  second : Group
  deriving Lean.ToExpr

def Group.check (s : Site) (b : Option Fixture) (path : Route) (dynamic : Bool) (g : Group) :=
  !g.rows.isEmpty && decide (g.rows.length ≤ Arrays.maxLength) &&
    g.rows.all (fun row => accepts path dynamic row.sample) &&
    !g.attempts.isEmpty && g.attempts.all (TemporalNumeric.legal s b) &&
    (!g.withOptions || decide (s.op = .fromString))

structure Group.OK (s : Site) (b : Option Fixture) (path : Route) (dynamic : Bool) (g : Group) : Prop where
  inputs : g.rows.isEmpty = false
  small : g.rows.length ≤ Arrays.maxLength
  ready : ReadyRows path dynamic g.rows
  calls : g.attempts.isEmpty = false
  admitted : ∀ a, a ∈ g.attempts → TemporalNumeric.legal s b a = true
  direct : g.withOptions = true → s.op = .fromString

theorem Group.checked {s b path dynamic g} (h : Group.check s b path dynamic g = true) :
    Group.OK s b path dynamic g := by
  simp only [Group.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨inputs,small⟩,rows⟩,calls⟩,attempts⟩,options⟩ := h
  refine ⟨inputs,small,(Values.checked_all _ _).mp rows,calls,
    (Values.checked_all _ _).mp attempts,?_⟩
  intro enabled
  exact options.resolve_left (by rw [enabled]; decide)

def check (p : Program) :=
  p.site.target.admitted && decide (TemporalNumeric.route p.site = some p.path) &&
    TemporalInvalid.prepared p.site p.binding &&
    (!p.initial || (decide (p.site.op = .fromString) && !Like.passes p.path .undef)) &&
    p.first.check p.site p.binding p.path true && p.second.check p.site p.binding p.path false

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  routeOK : TemporalNumeric.route p.site = some p.path
  setup : TemporalInvalid.prepared p.site p.binding = true
  before : p.initial = true → p.site.op = .fromString ∧ Like.passes p.path .undef = false
  first : Group.OK p.site p.binding p.path true p.first
  second : Group.OK p.site p.binding p.path false p.second

theorem checked {p} (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨listed,path⟩,setup⟩,start⟩,one⟩,two⟩ := h
  refine ⟨TemporalBuiltin.listed listed,path,setup,?_,Group.checked one,Group.checked two⟩
  intro enabled
  exact start.resolve_left (by rw [enabled]; decide)

end JsProof.Test262.TemporalWrong
