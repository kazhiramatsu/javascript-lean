import FlowTypedReverseRegion

/-! The short and long view share a history. Initialize the fifth
element through the long view. Each reversal is followed by two
readbacks from that same resulting history. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverseComposition
open TypedReverse
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open TypedArrayStates (bufferId targetId secondId)
open TypedArrayBrands (number)
open ByteConversions (Column atIndex)
open TypedSwapComposition (Reversed reversed_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {w : Witness} {le : Bool} {i id n m : Nat}
  {s t : Objects.DataViews.History} {len : Option Nat} {xs : Column}
  {q : TypedReverse.Plan} {p : Turn} {long : Bool} {es : List Element}
open TypedSwapComposition (Assigned assigned_iff Read read_iff)

def Paint (w : Witness) (le : Bool) : Nat → Column →
    Objects.DataViews.History → Objects.DataViews.History → Prop
  | _,[],s,t => s = t
  | i,x::xs,s,t => ∃ u, Assigned w le s i x u ∧ Paint w le (i+1) xs u t

theorem paint_iff : Paint w le i xs s t ↔ TypedReverse.Assignments w le i xs s t := by
  induction xs generalizing i s with
  | nil =>
    rw [Paint]
    exact ⟨by rintro rfl; exact .nil,fun h => by cases h; rfl⟩
  | cons _ _ ih =>
    rw [Paint]
    constructor
    · rintro ⟨_,first,last⟩; exact .next (assigned_iff.mp first) (ih.mp last)
    · intro ok
      cases ok with
      | next a b => exact ⟨_,assigned_iff.mpr a,ih.mpr b⟩

def Visible (w : Witness) (le : Bool) (s : Objects.DataViews.History) (xs : Column) :=
  w.length = some xs.length ∧ ∀ i x, atIndex xs i = some x → Read w le s i x

theorem visible_iff : Visible w le s xs ↔ Compared w le s xs :=
  ⟨fun ⟨size,all⟩ => ⟨size,fun i x hit => read_iff.mp (all i x hit)⟩,
   fun old => ⟨old.length,fun i x hit => read_iff.mpr (old.each i x hit)⟩⟩

def Turned (p : Turn) (long : Bool) (e : Element) (le : Bool)
    (s t : Objects.DataViews.History) :=
  (∃ a b, Paint (witness e targetId 4) le 0 p.xs s a ∧
    Paint (witness e secondId 5) le 4 [p.last] a b ∧
    Reversed (receiver e long) le (count long) 5 p.input b t (.object (receiver e long).id)) ∧
  Visible (witness e targetId 4) le t p.short ∧
  Visible (witness e secondId 5) le t p.wide ∧ Valid t

theorem turned_iff : Turned p long e le s t ↔ p.Run long e le s t := by
  constructor
  · rintro ⟨⟨a,b,u,v,done⟩,x,y,valid⟩
    exact ⟨⟨a,b,paint_iff.mp u,paint_iff.mp v,reversed_iff.mp done⟩,
      visible_iff.mp x,visible_iff.mp y,valid⟩
  · rintro ⟨⟨a,b,u,v,done⟩,x,y,valid⟩
    exact ⟨⟨a,b,paint_iff.mpr u,paint_iff.mpr v,reversed_iff.mpr done⟩,
      visible_iff.mpr x,visible_iff.mpr y,valid⟩

def Coupling (q : TypedReverse.Plan) (e : Element) (le : Bool)
    (s t : Objects.DataViews.History) :=
  Ready e targetId 4 (some 4) ∧ Ready e secondId 5 (some 5) ∧ Aliased e 4 5 ∧
  ∃ r, Turned q.first false e le s r ∧ Turned q.second true e le r t

theorem coupling_iff : Coupling q e le s t ↔ Coupled q e le s t := by
  rw [Coupling,ready_iff,ready_iff,aliased_iff]
  have both : (∃ r, Turned q.first false e le s r ∧ Turned q.second true e le r t) ↔
      (∃ r, q.first.Run false e le s r ∧ q.second.Run true e le r t) :=
    exists_congr fun _ => and_congr turned_iff turned_iff
  rw [both]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.small,h.large,h.shared,h.runs⟩⟩

end JsProof.Test262.TypedReverseComposition
