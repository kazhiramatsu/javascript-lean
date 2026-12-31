import Test262SmTypedReverseDeep

/-!
Validate genuine receivers in both realms. The own length getter would throw on a real Get, yet every swap uses only numeric indices and retains its receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReverse
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs source)
open SmTypedShell (order)
open TypedColumn (Normalized Converts)
open DataViews (Update History Encoding Admits replay)
open TypedReverse (row)
open TypedSwaps (Cells)

open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot result approve)
open TypedArrays.Mirror (window upper)

open SmTypedMethods (Rejected)

def entry : Entry := ⟨22,.prototype,"reverse",0,.validate⟩
theorem method : Method entry := ⟨rfl,rfl,rfl⟩

structure Trial where
  actual : Arg
  expected : Arg
  deriving Lean.ToExpr

def Trial.check (t : Trial) :=
  allowed t.actual && allowed t.expected && decide (t.expected.raw = t.actual.raw.reverse)

structure CheckedPair (t : Trial) : Prop where
  admissible : Permitted t.actual
  expected : Permitted t.expected
  mirrored : t.expected.raw = t.actual.raw.reverse

theorem checked_iff : t.check = true ↔ CheckedPair t := by
  rw [Trial.check,Bool.and_eq_true,Bool.and_eq_true,allowed_iff,allowed_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.admissible,h.expected⟩,h.mirrored⟩⟩

def Entered (c : Ctor) (a : Arg) :=
  let e := c.element
  let n := (a.column e).length
  let h := (config e n).store (live e n)
  TypedArrayBrands.call h (.object entry.id) target [] = none ∧
  TypedArrays.validate h.slots h.load target = .normal (SmTypedSeries.view e n) ∧
  TypedArrays.validate (fun i => if i = targetId then some (slot c a).view else none)
    (fun _ => (slot c a).capacity) target = .normal (slot c a)

theorem entered (started : ReadyView c a) : Entered c a := by
  have accepted := method.receiver c.element (Nat.le_trans started.short (by decide)) []
  refine ⟨accepted.1,accepted.2,?_⟩
  have active : (slot c a).outOfBounds = false := by
    have ok := started.length
    unfold Witness.length at ok
    cases h : (slot c a).capacity with
    | detached => rw [h] at ok; cases ok
    | live n =>
      rw [h] at ok
      cases b : (slot c a).outOfBounds with
      | true => rw [b] at ok;cases ok
      | false => rfl
  change (if (slot c a).outOfBounds then _ else _) = _
  rw [active];rfl

structure Passed (c : Ctor) (t : Trial) : Prop where
  left : ReadyView c t.actual
  right : ReadyView c t.expected
  valid : Entered c t.actual
  result : ∀ le, ∃ s u v j k, EqualAfter c t.actual t.expected le s u v j k

theorem pass (mem : c ∈ roster .any) (ok : CheckedPair t) : Passed c t :=
  let left := approve mem ok.admissible
  let right := approve mem ok.expected
  ⟨left,right,entered left,equal_after left right ok.mirrored⟩

structure Guarded (c : Ctor) (a : Arg) (msg : Text) : Prop where
  ready : ReadyView c a
  valid : Entered c a
  descriptor : Trap
  swapped : ∀ le, ∃ s t u, Born c a le s t ∧
    TypedArrayIndex.fetch (trap msg) ⟨slot c a,le,replay Update.word t⟩ installed SmTypedShadow.slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown msg)).2) ∧ Exchange c a le t u

theorem guarded_call (mem : c ∈ roster .any) (ok : Permitted a) (msg : Text) :
    Guarded c a msg := by
  have view := approve mem ok
  refine ⟨view,entered view,trapped,fun le => ?_⟩
  obtain ⟨s,t,image⟩ := view.born le
  obtain ⟨u,changed⟩ := swap view image
  refine ⟨s,t,u,image,?_,changed⟩
  rw [TypedArrayIndex.ordinary_fetch trapped.route];rfl

structure Program where
  arity : Nat
  calls : List Trial
  across : Trial
  last : Arg
  message : Text
  deriving Lean.ToExpr

def approved (p : Program) :=
  decide (p.arity = entry.arity) && decide (p.calls.length = 9) &&
  p.calls.all Trial.check && p.across.check && allowed p.last

structure Checks (p : Program) : Prop where
  length : p.arity = entry.arity
  count : p.calls.length = 9
  every : ∀ t ∈ p.calls, CheckedPair t
  foreign : CheckedPair p.across
  guarded : Permitted p.last

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,Values.checked_all,checked_iff,allowed_iff]
  exact ⟨fun h => ⟨h.1.1.1.1,h.1.1.1.2,fun t hit => checked_iff.mp (h.1.1.2 t hit),
      h.1.2,h.2⟩,fun h => ⟨⟨⟨⟨h.length,h.count⟩,fun t hit => checked_iff.mpr
      (h.every t hit)⟩,h.foreign⟩,h.guarded⟩⟩

structure Task (p : Program) (c : Ctor) : Prop where
  surface : Header entry c
  length : HarnessDeep.scalar (num entry.arity) (num p.arity) = true
  normal : ∀ t ∈ p.calls, Passed c t
  remote : Header entry (SmTypedWalk.peer c)
  across : Passed c p.across
  rejected : Rejected entry c
  trap : Guarded c p.last p.message

theorem task (ok : Checks p) (mem : c ∈ roster .any) : Task p c := by
  refine ⟨method.header _,?_,fun _ hit => pass mem (ok.every _ hit),
    method.header _,pass mem ok.foreign,method.rejected mem,guarded_call mem ok.guarded p.message⟩
  rw [ok.length];exact (HarnessDeep.scalar_iff ..).mpr rfl

def Runs (p : Program) := Checks p ∧ SmTypedShell.Complete .any (Task p) 10

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [checks_iff]
  exact ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr fun _ mem => task h mem⟩,And.left⟩

theorem each (run : Runs p) (member : c ∈ roster .any) : Task p c :=
  SmTypedShell.complete_iff.mp run.2 c member

end JsProof.Test262.SmTypedReverse
