import FlowTemporalBoundaryRun

/-!
The final next is mandatory. Its heap is computed, but its symbol
supply is not observed by the reference semantics. Change just this
last result while preserving all earlier VM actions and final bindings.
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

def retag (u : World S) (s : SymbolId) := {u with symbol := s}

theorem retag_turns {ls : List (Entry α)} {name : Key} {act : Body α S}
    (ran : Pass (turns strict r i name act true k ls e g) w a t b) (s : SymbolId) :
    Pass (turns strict r i name act true k ls e g) w a (retag t s) b := by
  rw [← List.append_nil ls,turns_append] at ran ⊢
  obtain ⟨f,m,l,first,done⟩ := ran
  refine ⟨f,m,l,first,?_⟩
  rw [turns,before_iff,ite_eq_left rfl,stop_iff] at done ⊢
  obtain ⟨eq,last,same⟩ := done
  exact ⟨eq,⟨last.step,last.done,last.kept⟩,same⟩

theorem retag_run (ran : Pass (run strict r pr g) w a t b) (s : SymbolId) :
    Pass (run strict r pr g) w a (retag t s) b := by
  rw [run,capture_iff,choose_iff] at ran ⊢
  obtain ⟨q,steps⟩ := ran
  obtain ⟨m,l,init,next⟩ := seq_iff.mp steps
  obtain ⟨u,d,openIt,last⟩ := seq_iff.mp next
  exact ⟨q,seq_iff.mpr ⟨m,l,init,seq_iff.mpr ⟨u,d,openIt,retag_turns last s⟩⟩⟩

theorem variation (ran : Pass (run strict r pr g) w a t b) :
    ∃ u, Pass (run strict r pr g) w a u b ∧ u.heap = t.heap ∧
      u.internal = t.internal ∧ u ≠ t :=
  ⟨_,retag_run ran (t.symbol+1),rfl,rfl,fun eq => Nat.succ_ne_self _ (congrArg World.symbol eq)⟩

end JsProof.Test262.TemporalBoundaryComposition
