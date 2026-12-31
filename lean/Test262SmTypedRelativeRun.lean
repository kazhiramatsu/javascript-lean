import Test262SmTypedRelativeLookup

/-!
Relate each repeated call to a construction and stable typed read under arbitrary property hooks. The final scope instantiates that universal property with a throwing own length accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedRelative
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

open SmTypedMethods (Method Header Rejected Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open TypedArrays.Relative (CheckedAt)

structure Site where
  elements : List Nat
  calls : List Query
  deriving Lean.ToExpr

def Site.input (s : Site) : Input := .literal s.elements

def Site.check (s : Site) (n : Nat) :=
  decide (s.calls.length = n) && checkInput s.input && s.calls.all (Query.check s.input.values)

structure Good (s : Site) (n : Nat) : Prop where
  size : s.calls.length = n
  data : Checked s.input
  checks : ∀ q ∈ s.calls, Query.check s.input.values q = true

theorem site_iff : Site.check s n = true ↔ Good s n := by
  rw [Site.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,input_iff,Values.checked_all]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.size,h.data⟩,h.checks⟩⟩

structure Completed (c : Ctor) (s : Site) (q : Query) : Prop where
  built : Ready c s.input
  entryPoint :
    let e := c.element
    let n := s.input.values.length
    let h := (config e n).store (live e n)
    TypedArrayBrands.call h (.object entry.id) target [.primitive (.number q.index)] = none ∧
    TypedArrays.validate h.slots h.load target = .normal (SmTypedSeries.view e n)
  visits : ∀ le, ∃ h t, Backed c s.input le h t ∧ ∀ call : Calls Unit, ∀ heap fuel,
    CheckedAt (ops (snapshot c s.input le t) call fuel) (some s.input.values.length) heap
      targetId (.primitive (.number q.index)) (.normal (.primitive q.answer),heap)
  compared : ∃ v, respond s.input.values q.index = some v ∧
    HarnessSelf.equal (.primitive v) (.primitive q.answer) = true

theorem completed (mem : c ∈ roster .any) (ok : Good s n) (hit : q ∈ s.calls) : Completed c s q := by
  have init := ready mem ok.data
  have query := ok.checks _ hit
  have small : s.input.values.length ≤ 10 := by rw [Input.length];exact ok.data.size
  refine ⟨init,method.receiver _ init.small _,fun le => ?_,
    q.answer,of_decide_eq_true query,(HarnessSelf.same_iff ..).mpr rfl⟩
  obtain ⟨h,t,image,stored⟩ := init.indexed le
  refine ⟨h,t,image,fun call heap fuel => ?_⟩
  have run := evaluated stored small query call heap fuel
  rw [stored.size] at run
  exact run

structure Program where
  arity : Nat
  first : Site
  second : Site
  third : Site
  across : Site
  last : Site
  message : Text
  deriving Lean.ToExpr

def approved (p : Program) :=
  decide (p.arity = entry.arity) && p.first.check 2 && p.second.check 3 &&
    p.third.check 10 && p.across.check 1 && p.last.check 1

structure Checks (p : Program) : Prop where
  arity : p.arity = entry.arity
  first : Good p.first 2
  second : Good p.second 3
  third : Good p.third 10
  across : Good p.across 1
  last : Good p.last 1

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,site_iff,site_iff,site_iff,site_iff,site_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨ar,a⟩,b⟩,c⟩,d⟩,e⟩
    exact ⟨ar,a,b,c,d,e⟩
  · exact fun h => ⟨⟨⟨⟨⟨h.arity,h.first⟩,h.second⟩,h.third⟩,h.across⟩,h.last⟩

def Passed (c : Ctor) (s : Site) := ∀ q ∈ s.calls, Completed c s q

structure Hostile (c : Ctor) (s : Site) (msg : Text) : Prop where
  descriptor : Trap
  results : ∀ q ∈ s.calls, ∀ le, ∃ h t, Backed c s.input le h t ∧
    TypedArrayIndex.fetch (trap msg) (snapshot c s.input le t) installed SmTypedShadow.slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown msg)).2) ∧
    CheckedAt (ops (snapshot c s.input le t) (trap msg) 2) (some s.input.values.length)
      installed targetId (.primitive (.number q.index)) (.normal (.primitive q.answer),installed)

theorem hostile (done : Passed c s) (msg : Text) : Hostile c s msg := by
  refine ⟨trapped,fun q hit le => ?_⟩
  obtain ⟨h,t,bytes,run⟩ := (done q hit).visits le
  exact ⟨h,t,bytes,poison ..,run _ _ _⟩

structure Task (p : Program) (c : Ctor) : Prop where
  surface : Header entry c
  length : HarnessSelf.equal (num entry.arity) (num p.arity) = true
  first : Passed c p.first
  second : Passed c p.second
  third : Passed c p.third
  remote : Header entry (SmTypedWalk.peer c)
  across : Passed c p.across
  rejected : Rejected entry c
  last : Passed c p.last
  guard : Hostile c p.last p.message

theorem task (ok : Checks p) (mem : c ∈ roster .any) : Task p c := by
  have last : Passed c p.last := fun _ hit => completed mem ok.last hit
  refine ⟨method.header c,?_,fun _ => completed mem ok.first,fun _ => completed mem ok.second,
    fun _ => completed mem ok.third,method.header _,fun _ => completed mem ok.across,
    method.rejected mem,last,hostile last p.message⟩
  rw [ok.arity];exact (HarnessSelf.same_iff ..).mpr rfl

def Runs (p : Program) := Checks p ∧ SmTypedShell.Complete .any (Task p) 10

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [checks_iff]
  exact ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr fun _ mem => task h mem⟩,And.left⟩

theorem each (run : Runs p) (member : c ∈ roster .any) : Task p c :=
  SmTypedShell.complete_iff.mp run.2 c member

end JsProof.Test262.SmTypedRelative
