import JModelProxyRemoveOutcome
import Test262ProxyRemove

/-! The lexical mode is the mode used for every delete. A cut in
the command stream identifies both boundary heaps, even when a
false response was observed via a strict TypeError assertion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelete
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num)
open Test262.ProxyForward (inert trapId targetId handlerId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyRemove (Section Model Action Expect ops Removed accept)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {mode : Bool} {want : Expect} {xs ys : List Action}

theorem occurrence :
    Walk (action s mode) h (xs ++ .delete k want :: ys) t ↔
      ∃ a b, Walk (action s mode) h xs a ∧ Visit s mode a k want b ∧
        Walk (action s mode) b ys t := by
  rw [TransferVM.splice]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => visit

theorem started :
    Test262.ProxyRemove.Trace s mode h xs ↔ ∃ t, Walk (action s mode) h xs t := by
  refine ProxyCommit.program (edge := Test262.ProxyRemove.Step s mode) (fun _ => .done) ?_ step_iff
  intro h a tail
  constructor
  · intro tr; cases tr with | more first last => exact ⟨_,first,last⟩
  · exact fun ⟨_,first,last⟩ => .more first last

def Completed (s : Section) (mode : Bool) := ∃ t,
  Walk (action s mode) s.initial s.actions t ∧
  ∀ xs k want ys, s.actions = xs ++ .delete k want :: ys →
    ∃ a b, Walk (action s mode) s.initial xs a ∧ Visit s mode a k want b ∧
      Walk (action s mode) b ys t

theorem completed (s : Section) (mode) :
    Test262.ProxyRemove.Trace s mode s.initial s.actions ↔ Completed s mode := by
  rw [started]
  constructor
  · rintro ⟨t,tr⟩
    exact ⟨t,tr,fun _ _ _ _ eq => occurrence.mp (eq ▸ tr)⟩
  · exact fun ⟨t,tr,_⟩ => ⟨t,tr⟩

def Checked (mode : Bool) (p : Test262.ProxyRemove.Program) := ∀ s ∈ p, Completed s mode

theorem checked (mode p) : Test262.ProxyRemove.Passed mode p ↔ Checked mode p :=
  ⟨fun h s hs => (completed s mode).mp (h s hs),
   fun h s hs => (completed s mode).mpr (h s hs)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict : Bool} :
    Test262.ProxyRemove.Pass strict src ↔ Accepted sys first Test262.ProxyRemove.lexAll
      Test262.ProxyRemove.parse strict src (Checked strict) :=
  Series.file (checked strict)

end JsProof.JSCert.Registered.ProxyDelete
