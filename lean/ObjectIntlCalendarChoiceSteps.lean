import ObjectIntlCalendarChoiceOptions
import ObjectIntlResolved

/-!
Keep formatter construction, resolvedOptions and property reads
separate. Stack index 0 denotes the latest value, even across calls
with an equal option bag. Readback projects both fields of one fresh
ordinary result object without assuming an order of later fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CalendarChoice
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick)
open Catalogue (supported)
open Language (parts)
open Locales (text)
open NumericAbrupt (Ready Caught)

open Options.Record (result string localeKey)

def surface (a : Answer) := result a.locale [("calendar",a.calendar)]

structure Result (h : Heap Unit) (a : Answer) : Prop where
  fresh : h.node h.nodes.length = none
  locale : ∀ call, Get call (h.allocate (surface a)).2 h.nodes.length
    localeKey (.object h.nodes.length) 1 (.normal (string a.locale),(h.allocate (surface a)).2)
  calendar : ∀ call, Get call (h.allocate (surface a)).2 h.nodes.length
    (Options.field "calendar") (.object h.nodes.length) 1
    (.normal (string a.calendar),(h.allocate (surface a)).2)

theorem readback (h : Heap Unit) (a : Answer) : Result h a := by
  have hit := Heap.node_allocate h (surface a)
  refine ⟨Heap.allocate_fresh h (surface a),?_,?_⟩
  · intro call
    exact ⟨_,.own hit (show (surface a).own localeKey = some (.fresh (string a.locale)) from rfl),.data⟩
  · intro call
    exact ⟨_,.own hit (show (surface a).own (Options.field "calendar") =
      some (.fresh (string a.calendar)) from rfl),.data⟩

structure State where
  objects : List Answer := []
  results : List Answer := []
  count : Nat := 0

def State.add (s : State) (a) := {s with objects := a::s.objects}
def State.record (s : State) (a) := {s with results := a::s.results}
def State.done (s : State) := {s with count := s.count + 1}

inductive Expr
  | literal (v : Text)
  | calendar (i : Nat)
  | locale (i : Nat)
  deriving Repr, Lean.ToExpr

def Expr.value (s : State) : Expr → Option Text
  | .literal x => some x
  | .calendar i => ((s.results.drop i).head?).map Answer.calendar
  | .locale i => ((s.results.drop i).head?).map Answer.locale

inductive Test
  | same (x y : Expr) (positive : Bool)
  | includes (xs : List Text) (extra : Option Expr) (x : Expr)
  deriving Repr, Lean.ToExpr

structure Check where
  actual : Text
  expected : List Text
  positive : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def Test.sees (s : State) : Test → Option Check
  | .same x y sense => do return ⟨← x.value s,[← y.value s],sense⟩
  | .includes xs extra x => do
    let ys ← match extra with
      | none => some xs
      | some y => (y.value s).map (fun v => xs ++ [v])
    return ⟨← x.value s,ys,true⟩

def Check.accept (c : Check) :=
  decide (c.expected.any (fun t => decide (t = c.actual)) = c.positive)

inductive Operation
  | make (q : Query)
  | snapshot (i : Nat)
  | compare (test : Test)
  | throws (v : Text)
  deriving Repr, Lean.ToExpr

inductive Verdict
  | passed (count : Nat)
  | first (earlier : Nat) (failed : Check)
  deriving DecidableEq, Repr, Lean.ToExpr

def run (d : Catalog) (edition : Bool) : State → List Operation → Option Verdict
  | s,[] => some (.passed s.count)
  | s,.make q::ops =>
    if wellFormed q then run d edition (s.add (resolve d edition q)) ops else none
  | s,.snapshot i::ops => match (s.objects.drop i).head? with
    | some a => run d edition (s.record a) ops
    | none => none
  | s,.throws v::ops =>
    if Strings.allowed v && !LocaleOptions.inType v then run d edition s.done ops else none
  | s,.compare c::ops => match c.sees s with
    | none => none
    | some obs =>
      if obs.accept then run d edition s.done ops else some (.first s.count obs)

end JsProof.Objects.Intl.CalendarChoice
