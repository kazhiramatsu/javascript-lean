import Test262TypedSortMutation

/-!
Three forms of comparator argument. Missing and explicit undefined
use CompareTypedArrayElements. A pure zero callback ties every pair.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedColumn (Built witness ready)
open TypedChange (Gathered)
open TypedArrayIndex (Sample)
open ArraySort (Keyer SortKey)
open TypedArrays.Order (order)
open TypedArrays.Species (big)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Comparator where
  | omitted | undef | zero
  deriving Repr, Lean.ToExpr, DecidableEq

def Comparator.args : Comparator → List V
  | .omitted => []
  | .undef => [.undef]
  | .zero => [.object callbackId]

def Comparator.keyer (e : Element) : Comparator → Keyer
  | .zero => fun _ => some (.numeric 0)
  | _ => TypedArrays.Order.key (big e)

def method : Entry := ⟨26,.prototype,"sort",1,.comparator⟩

def Opens (c : Comparator) (l : Layout) (n : Nat) :=
  let h := TypedArrayFamily.projection l.kind .prototype (.named "sort")
  let k := TypedArrayProperties.propertyKey (.named "sort")
  let state := l.store (.live n)
  (∀ fn : Calls Unit, Get fn h (TypedArrayFamily.address .prototype l.kind) k target 2
    (.normal (.object method.id),h)) ∧
  TypedArrayBrands.call state (.object method.id) target c.args = none ∧
  TypedArrayBrands.comparatorOK state c.args = true ∧
  TypedArrays.validate state.slots state.load target = .normal (l.record (.live n))

theorem opens (c : Comparator) {l : Layout} {n : Nat} (fits : l.view.Fits n) : Opens c l n := by
  have installed : resolve .prototype "sort" = some method := rfl
  have pair := TypedArrayStates.inherited_method installed l (.live n) c.args
  have live := TypedArrayStates.live fits
  have check : TypedArrayBrands.checkReceiver (l.store (.live n)) target = none := by
    rw [TypedArrayBrands.checkReceiver,live]
  refine ⟨pair.1,pair.2.trans ?_,?_,live⟩
  · cases c <;> exact check
  · cases c <;> rfl

inductive Mode where
  | once | again | tie
  deriving Repr, Lean.ToExpr, DecidableEq

def Mode.first : Mode → Comparator
  | .again => .undef
  | _ => .omitted

def Mode.next : Mode → Option Comparator
  | .once => none
  | .again => some .omitted
  | .tie => some .zero

structure Row where
  xs : Column
  mode : Mode
  expected : Column
  deriving Repr, Lean.ToExpr

def again (c : Option Comparator) (e : Element) (ys : Column) : Bool :=
  match c with
  | none => true
  | some cmp => decide (order (cmp.keyer e) ys = some ys)

def check (e : Element) (r : Row) (xs : Column) :=
  decide (order (r.mode.first.keyer e) xs = some r.expected ∧
    normalize e r.expected = some r.expected) &&
  again r.mode.next e r.expected

def valid (via : Bool) (e : Element) (r : Row) :=
  decide (r.xs.length ≤ 10) && ready via r.xs e &&
    (normalize e r.xs).any (check e r)

variable {w : Witness} {le : Bool} {e : Element} {ys : Column} {s : History}
  {c : Option Comparator}

inductive Completes (w : Witness) (le : Bool) (c : Comparator) (xs ys : Column)
    (s t : History) : Objects.Completion V → Prop where
  | self : Reordered w le (c.keyer w.view.element) xs ys s t →
      Completes w le c xs ys s t (.normal (.object w.id))

theorem Completes.identity {cmp : Comparator} {xs : Column} {t : History}
    {result : Objects.Completion V} (end_ : Completes w le cmp xs ys s t result) :
    result = .normal (.object w.id) ∧
    Reordered w le (cmp.keyer w.view.element) xs ys s t := by
  cases end_ with
  | self done => exact ⟨rfl,done⟩

def Repeated (w : Witness) (le : Bool) (ys : Column) (t : History) :
    Option Comparator → Prop
  | none => True
  | some cmp => ∃ u, Completes w le cmp ys ys t u (.normal (.object w.id))

theorem repeatable (present : Filled w le s ys) (norm : Normalized w.view.element ys ys)
    (ok : again c w.view.element ys = true) : Repeated w le ys s c := by
  cases c with
  | none => trivial
  | some cmp =>
    obtain ⟨u,done⟩ := reorder present (k:=cmp.keyer w.view.element) (ys:=ys)
      (TypedArrays.Order.order_iff.mp (of_decide_eq_true ok)) norm
    exact ⟨u,.self done⟩

def Invoke (via : Bool) (r : Row) (e : Element) (f : Factory) (le : Bool) :=
  let req := ((TypedColumn.input via r.xs).sample e).request
  let w := witness via r.xs e f
  (∀ c, Opens c (req.layout e f) (req.capacity e)) ∧ w.id = targetId ∧
  ∃ xs s t, Built via r.xs xs e f le s ∧
    Completes w le r.mode.first xs r.expected s t (.normal target) ∧
    Repeated w le r.expected t r.mode.next

theorem invoke {via : Bool} {r : Row} {f : Factory} {flags : Features}
    (ok : valid via e r = true) (off : via = true → flags.immutable = false)
    (selected : f ∈ TypedCtorNew.options via flags) (le : Bool) : Invoke via r e f le := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨small,input⟩,answer⟩ := ok
  cases norm : normalize e r.xs with
  | none => rw [norm] at answer;cases answer
  | some xs =>
    rw [norm] at answer
    change check e r xs = true at answer
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at answer
    obtain ⟨⟨order,exact⟩,rerun⟩ := answer
    obtain ⟨s,built⟩ := TypedColumn.built (flags:=flags) input norm off selected le
    have start : Filled (witness via r.xs e f) le s xs :=
      filled (named (built.normalized.length ▸ small)) (built.sizeOf Update.word)
        (fun _ h => by cases h) built.writes
    have output : Normalized (witness via r.xs e f).view.element r.expected r.expected :=
      TypedColumn.normalize_iff.mp exact
    obtain ⟨t,run⟩ := reorder start (TypedArrays.Order.order_iff.mp order) output
    have fit := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp input).1 f
    exact ⟨fun _ => opens _ fit,rfl,xs,s,t,built,.self run,repeatable run.returned output rerun⟩
end JsProof.Test262.TypedSort
