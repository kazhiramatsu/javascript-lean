import Test262TypedRABCopyMemory
import Test262TypedRangeRealm
import Test262TypedRABSpanEffect

/-!
The valueOf call switches from the original length witness to a
new one. The optional tail writes belong to the callback, so a copy
that subsequently clips its count still sees those effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (Rule Writes empty)
open IteratorSearch (Edit argument start update)
open ArrayRange (Copy)
open TypedArrays.Ranges (Request Runs live original copy25 copy26)
open TypedArrays.Ranges (prepare runs_iff Plan)
open IteratorResizeCallback (State Memory)

def Call.request (q : Call) : Request :=
  let last : V := (q.finish.map num).getD .undef
  match q.slot with
  | .target => .copyWithin (.object argument) (num q.other) last
  | .first => .copyWithin (num q.other) (.object argument) last
  | .last => .copyWithin (num q.other) last (.object argument)

def Scenario.view (r : Scenario) := IteratorSearch.view r.fixed 4
def Scenario.edit (r : Scenario) : Edit := ⟨r.resize,.ofNat r.returns⟩
def Scenario.tail (r : Scenario) := if r.growth then 2 else 0
def Scenario.after (r : Scenario) (s : Buffer) := Rule.linear.write 4 r.tail (s.after r.resize)
def Scenario.good (r : Scenario) :=
  decide (r.resize ≤ 8) && Rule.linear.valid r.resize 4 r.tail

def check (r : Scenario) (s : Buffer) (h : Memory) :=
  r.view.length (if h.extra.resized then r.resize else s.size)

def machine (r : Scenario) (s : Buffer) :=
  TypedRange.operations (check r s) r.edit.methods false

def classify (r : Scenario) (s : Buffer) (q : Call) : Option (Option Copy) := do
  guard (decide (r.view.length s.size = some 4))
  let (out,t) ← prepare (machine r s) start q.request
  guard t.extra.resized
  match out with
  | .typeError =>
    guard (decide (r.view.length r.resize = none))
    return none
  | .normal (.copyWithin c n) =>
    guard (decide (r.fixed = false ∧ n = (r.after s).size))
    return some c
  | _ => none

def result (s : Buffer) : Option Copy → Objects.Completion Plan
  | none => .typeError
  | some c => .normal (.copyWithin c s.size)

structure Classified (r : Scenario) (s : Buffer) (q : Call) (path : Option Copy) : Prop where
  first : r.view.length s.size = some 4
  effect : ∃ t, Runs (machine r s) start q.request (result (r.after s) path,t) ∧
    t.extra.resized = true
  late : match path with
    | none => r.view.length r.resize = none
    | some _ => r.fixed = false

variable {r : Scenario} {s : Buffer} {q : Call} {path : Option Copy}
  {e : Element} {le : Bool} {b t : Block}

theorem classified (ok : classify r s q = some path) : Classified r s q path := by
  obtain ⟨_,good,rest⟩ := unpack ok
  obtain ⟨⟨out,h⟩,run,rest⟩ := unpack rest
  obtain ⟨_,cast,rest⟩ := unpack rest
  have first := of_decide_eq_true (guarded good)
  have late := guarded cast
  cases out with
  | throwValue => cases rest
  | typeError =>
    obtain ⟨_,bad,answer⟩ := unpack rest
    cases answer
    exact ⟨first,⟨h,runs_iff.mp run,late⟩,of_decide_eq_true (guarded bad)⟩
  | normal plan =>
    cases plan with
    | fill => cases rest
    | copyWithin c n =>
      obtain ⟨_,length,answer⟩ := unpack rest
      cases answer
      obtain ⟨short,rfl⟩ := of_decide_eq_true (guarded length)
      exact ⟨first,⟨h,runs_iff.mp run,late⟩,short⟩

def layout (r : Scenario) (e : Element) : TypedArrayStates.Layout :=
  ⟨e,0,r.view.count⟩

structure Hook (r : Scenario) (s : Buffer) (e : Element) (le : Bool) (b t : Block) : Prop where
  lookup : TypedRange.Lookup "copyWithin" TypedRange.method (layout r e) (.live b.size)
  conversion : TypedRABSpan.Converted r.edit
  index : TypedRABSpan.capacity r.resize e
  resized : ∃ mid, Resize 0 b (r.resize*e.bytes) true (true,mid) ∧
    Writes e le .linear 4 r.tail (s.after r.resize) mid t
  after : Image e le (r.after s) t
  witnesses : ∀ h, (machine r s).check h =
    (r.view.record e (if h.extra.resized then t else b)).length

theorem hooked (ok : r.good = true) (initial : Image e le s b) :
    ∃ t, Hook r s e le b t := by
  obtain ⟨bound,writes⟩ := Bool.and_eq_true_iff.mp ok
  have small := of_decide_eq_true bound
  obtain ⟨mid,resized,latest⟩ := initial.change small
  obtain ⟨last,ran,post⟩ := IteratorStable.rewrite_cells (r:=.linear) latest (i:=4)
    (n:=r.tail) writes
  refine ⟨last,TypedRange.copy_lookup _ _,IteratorSearch.valueOf _,TypedRABSpan.indexed small _,
    ⟨mid,resized,ran⟩,post,?_⟩
  intro h
  change check r s h = _
  rw [check]
  cases h.extra.resized
  · exact (IteratorResize.measured initial).symm
  · rw [ite_eq_left rfl,ite_eq_left rfl,IteratorResize.measured post]
    rw [Scenario.tail]
    cases r.growth <;> rfl
end JsProof.Test262.TypedRABCopy
