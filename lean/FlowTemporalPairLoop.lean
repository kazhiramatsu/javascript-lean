import FlowTemporalPairChecks
import FlowTemporalPairTail

/-!
One table iteration destructures the four positions, introduces
outer const declarations, checks both samples and executes the
kind-dependent suffix. Splitting the walk preserves the next index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalMatrixComposition (Implements pattern pattern_iff)
variable {rows more : List (Entry Slot)}

def iteration (strict : Bool) (r : Host) (c : Context) (target : Object)
    (item : Entry Slot) : Plan S :=
  seq (pattern r item.id item.item.values) <|
    choose fun e =>
    before (fun _ _ => Vars strict target item.item.bindings e) <|
      choose fun g => seq (checks strict r c item.item target e g)
        (tail strict r c item.item e g)

theorem iteration_iff : Implements (S:=S) (iteration strict r c target)
    (TemporalPair.Iteration strict r c target) := by
  intro item w a t b
  rw [iteration,seq_iff]
  constructor
  · rintro ⟨m,d,pattern,rest⟩
    obtain ⟨first,rfl⟩ := pattern_iff.mp pattern
    obtain ⟨e,inner⟩ := choose_iff.mp rest
    rw [before_iff,vars_iff,choose_iff] at inner
    obtain ⟨block,g,both⟩ := inner
    obtain ⟨u,l,compare,last⟩ := seq_iff.mp both
    exact ⟨m,e,g,u,l,first,block,checks_iff.mp compare,tail_iff.mp last⟩
  · rintro ⟨m,e,g,u,l,first,block,compare,last⟩
    exact ⟨m,_,pattern_iff.mpr ⟨first,rfl⟩,choose_iff.mpr
      ⟨e,before_iff.mpr ⟨vars_iff.mpr block,choose_iff.mpr
        ⟨g,seq_iff.mpr ⟨u,l,checks_iff.mpr compare,tail_iff.mpr last⟩⟩⟩⟩⟩

theorem walk_append :
    Pass (TemporalMatrixComposition.walk r i Entry.cell
      (iteration strict r c target) n (rows ++ more)) w a t b ↔
    ∃ u l, Pass (segment r.prior i Entry.cell (iteration strict r c target) n rows) w a u l ∧
      Pass (TemporalMatrixComposition.walk r i Entry.cell
        (iteration strict r c target) (n + rows.length) more) u l t b :=
  TemporalMatrixComposition.walk_append

end JsProof.Test262.TemporalPairComposition
