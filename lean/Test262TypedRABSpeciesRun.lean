import Test262TypedRABSpeciesOrder

/-!
The loop case applies to every intrinsic ctor and empty subclass in
the helper roster. The constructor receives an old-size argument with
an independent fresh block. Content and exception checks use real
element widths and the post-construction source image.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed Witness SetRead)
open TypedArrays.Window (Prepared Request Span FreshCopy Refreshed Invoked)
open TypedArrays.Transfer (lane)
open DataViews (Bytes zeros pack pack_congr)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Region Image Buffer extent)
open IteratorResizeCallback (cells normalize emitted)
open TypedRABWindow (Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpecies (resultId outputBuffer)
open TypedRABCallback (source)
open TypedRABSlice (output)

open TypedArrays.Species (Produced)
open TypedRABSlice (current)
open TypedSpecies (selection)

open TypedRABSlice (accepts recheck verdict)
open TypedRABWindow (ops initial)
open IteratorStable (Rule Writes empty)

def Scenario.view (p : Scenario) := IteratorSearch.view p.fixed p.n
def Scenario.count (p : Scenario) := if p.write.isSome then p.n else 0
def Scenario.rule (p : Scenario) := Rule.constant (p.write.getD 0)
def Scenario.data (p : Scenario) := p.rule.write 0 p.count (empty p.n)
def Scenario.span (p : Scenario) := p.args.span p.n

def Scenario.check (p : Scenario) (big : Bool) :=
  accepts p.view p.span (p.data.after p.next) big p.result

def Scenario.valid (p : Scenario) :=
  decide (p.n ≤ 8 ∧ p.next ≤ 8 ∧ p.data.size = p.n) && p.rule.valid p.n 0 p.count &&
    p.check false && p.check true

structure Executed (p : Scenario) (e : Element) (le : Bool) (b t : Block) : Prop where
  write : Writes e le p.rule 0 p.count (empty p.n) (extent e p.n zeros) b
  initial : Image e le p.data b
  layout : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (p.n*e.bytes)
  live : (p.view.record e b).length = some p.n
  prepared : Prepared ops (p.view.record e b) p.args.request TypedRABWindow.initial
    (.normal p.span,TypedRABWindow.initial)
  index : TypedRABSpan.capacity p.next e
  resize : ∀ d, Forwarded p.view e b t p.span.count (p.next*e.bytes) d
  latest : Image e le (p.data.after p.next) t
  result : Observed p.view p.span e le b t p.result

def Run (p : Scenario) (le : Bool) (e : Element) := ∃ b t, Executed p e le b t

theorem executed {p : Scenario} (ok : p.valid = true) (le : Bool) (e : Element) : Run p le e := by
  obtain ⟨x,big⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,num⟩ := Bool.and_eq_true_iff.mp x
  obtain ⟨bound,writes⟩ := Bool.and_eq_true_iff.mp x
  obtain ⟨small,late,sized⟩ := of_decide_eq_true bound
  obtain ⟨b,given,image⟩ := IteratorStable.rewrite_cells (r:=p.rule)
    (IteratorStable.empty_image e le small) (i:=0) (n:=p.count) writes
  have aligned := IteratorResize.construct (r:=p.view) (n:=p.n) (by
    rw [Scenario.view,IteratorSearch.view]
    cases p.fixed <;> simp only [Region.endPos,Bool.false_eq_true,ite_false,ite_true,
      Option.getD_none,Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le]) e
  have len : (p.view.record e b).length = some p.n := by
    rw [IteratorResize.measured (s:=p.data) image,sized,Scenario.view,IteratorSearch.view]
    cases p.fixed <;> simp only [Region.length,Region.endPos,Bool.false_eq_true,ite_false,ite_true,
      Option.getD_none,Option.getD_some,Nat.zero_add,Nat.le_refl,Nat.zero_le,Nat.sub_zero]
  obtain ⟨t,resize,post⟩ := image.change late
  have accept : p.check (format e).big = true := by cases (format e).big;exact num;exact big
  exact ⟨b,t,given,image,aligned,len,prepared len _,TypedRABSpan.indexed late _,
    fun d => forwarded _ _ _ d resize,post,observed post accept _⟩
end JsProof.Test262.TypedRABSpecies
