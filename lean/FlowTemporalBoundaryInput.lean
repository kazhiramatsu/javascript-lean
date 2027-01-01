import FlowTemporalBoundaryScope

/-!
Prepare two arrays in one global environment. In an admitted initial
world the built-in slots, both tables, and the options receiver follow
from the actual sequence of declarations and their frame conditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Live durationAt dateAt durationStable dateStable bindings Input)
open TemporalBoundary.Dense (Methods)
open TemporalMerge (OptionAt)
variable {opt : ObjectId}

def input (strict : Bool) (r : Host) (pr : TemporalBoundary.Program)
    (ds : List (Entry Amount)) (xs : List (Entry Start)) (opt i j : ObjectId) (e : Env) : Plan S :=
  scopedPlan strict (bindings pr.params opt i j ds xs) e <|
    seq (push (TemporalMerge.options r.base) opt) <|
    seq (literal r (construct strict r) (durationAt r) pr.durations ds i)
      (literal r (fromDate strict r pr.params opt) (dateAt r pr.params) pr.dates xs j)

theorem input_iff (live : Live r pr.params w) (methods : Methods r w) :
    Pass (input strict r pr ds xs opt i j e) w a t b ↔ Input strict r pr w a ds xs opt i j e t b := by
  rw [input,scopedPlan_iff,seq_iff]
  constructor
  · rintro ⟨⟨z,d,option,rows⟩,scope⟩
    obtain ⟨rfl,rfl,rfl⟩ := push_iff.mp option
    obtain ⟨m,l,one,two⟩ := seq_iff.mp rows
    have left := (literal_iff construct_iff (durationStable _)).mp one
    have right := (literal_iff fromDate_iff (dateStable _ _)).mp two
    obtain ⟨_,node,empty,step⟩ := w.push_state (TemporalMerge.options r.base) none
    have seen : OptionAt r.base (w.push (TemporalMerge.options r.base) none) w.heap.nodes.length :=
      ⟨node,empty⟩
    have ex := left.kept.trans right.kept
    have all := (TemporalDay.same step _).trans ex
    exact ⟨rfl,⟨m,l,left,right⟩,scope,seen.keep ex.kept,
      ⟨live.keep all.kept,methods.keep all.kept,left.inputs,right.inputs,
        left.array.keep right.kept.kept,right.array,left.stored.keep (durationStable _) right.kept,
        right.stored⟩,all⟩
  · rintro ⟨rfl,⟨m,l,left,right⟩,scope,_⟩
    exact ⟨⟨_,_,push_iff.mpr ⟨rfl,rfl,rfl⟩,seq_iff.mpr
      ⟨m,l,(literal_iff construct_iff (durationStable _)).mpr left,
        (literal_iff fromDate_iff (dateStable _ _)).mpr right⟩⟩,scope⟩

end JsProof.Test262.TemporalBoundaryComposition
