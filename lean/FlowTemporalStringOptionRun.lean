import FlowTemporalStringOptionReturn
import FlowTemporalEvaluateCore

/-!
Execute a single plan with the old arithmetic certificate fixed.
The VM recomputes the actual receiver and argument identities from
source. It handles every exception, then invokes the observer. Precise
inversion uses no check on a guessed final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

theorem initial_context (valid : Computes p m u a arg out) (made : Setup r w p a arg i args t) :
    Bound r t p a arg i args ∧ w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨i',args',t',other,ctx,ext⟩ := TemporalStringOption.setup r w valid
  obtain ⟨same,rfl⟩ := TemporalWorld.deterministic (sys := TemporalWorld.system)
    (prepare_iff.mpr made) (prepare_iff.mpr other)
  cases same
  refine ⟨ctx,ext,?_⟩
  clear ctx valid other
  cases made with
  | single _ _ fresh => exact (TemporalDeltaComposition.spawned fresh).2.2
  | add _ _ _ left right _ | pair _ _ _ left right _ =>
    exact (TemporalDeltaComposition.spawned right).2.2.trans
      (TemporalDeltaComposition.spawned left).2.2

def invoke (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalStringOption.Program)
    (a : Point) (arg : Option Point) (i : ObjectId) (args : List V)
    (out : TemporalStringOption.Output) : Code S Unit :=
  seq (trials strict r e p a arg i args negatives) (observer strict r p a arg i args out)

theorem invoke_iff (clean : Clear r w) (ctx : Bound r w p a arg i args)
    (h : Checked p m u a arg out) :
    Flow.Runs sys (invoke strict r e p a arg i args out) w () z ↔
      ∃ t, Walk strict r e p a arg i args negatives w t ∧
        Returns strict r p a arg i args m u out t z := by
  rw [invoke,seq_iff]
  constructor
  · rintro ⟨_,head,tail⟩
    have walk := (trials_iff clean ctx h.order.text).mp head
    have ext := (negatives_frame clean walk).1
    exact ⟨_,walk,(observer_iff (clean.preserved ext) (ctx.later ext) h).mp tail⟩
  · rintro ⟨_,head,tail⟩
    have ext := (negatives_frame clean head).1
    exact ⟨_,(trials_iff clean ctx h.order.text).mpr head,
      (observer_iff (clean.preserved ext) (ctx.later ext) h).mpr tail⟩

def compile (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalStringOption.Program)
    (out : TemporalStringOption.Output) : Code S (Point × Option Point) :=
  (prepare r p).bind fun (a,arg,i,args) =>
    seq (invoke strict r e p a arg i args out) (.done (a,arg))

theorem run_iff (clean : Clear r w) (h : Checked p m u a arg out) :
    Flow.Runs sys (compile strict r e p out) w (a,arg) z ↔
      Executed strict r e p m u a arg out w z := by
  rw [compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_,_,_⟩,_,start,tail⟩
    obtain ⟨_,run,done⟩ := seq_iff.mp tail
    cases done
    have init := prepare_iff.mp start
    obtain ⟨ctx,wt,_⟩ := initial_context h.evaluation init
    obtain ⟨_,head,last⟩ := (invoke_iff (clean.preserved wt) ctx h).mp run
    have tv := (negatives_frame (clean.preserved wt) head).1
    have wv := World.append wt tv
    exact ⟨_,_,_,_,init,head,last,World.append wv
      (observer_frame (clean.preserved wv) last).1⟩
  · rintro ⟨_,_,_,_,init,head,last,_⟩
    obtain ⟨ctx,wt,_⟩ := initial_context h.evaluation init
    exact ⟨(a,arg,_,_),_,prepare_iff.mpr init,seq_iff.mpr ⟨_,
      (invoke_iff (clean.preserved wt) ctx h).mpr ⟨_,head,last⟩,.done⟩⟩

theorem execution_iff (clean : Clear r w) (h : Checked p m u a arg out) :
    TemporalWorld.Trace (compile strict r e p out) w (a,arg) z ↔
      Executed strict r e p m u a arg out w z :=
  TemporalWorld.trace_iff.trans (run_iff clean h)

theorem projection (clean : Clear r w) (h : Checked p m u a arg out)
    (ok : Executed strict r e p m u a arg out w z) :
    TemporalPlans.evaluate (compile strict r e p out) w = some ((a,arg),z) ∧
      w.extendsHeap z ∧ z.symbol = w.symbol + 1 := by
  refine ⟨TemporalPlans.computed.mp ((execution_iff clean h).mpr ok),?_⟩
  obtain ⟨_,_,_,_,init,head,last,ext⟩ := ok
  obtain ⟨_,wt,sym⟩ := initial_context h.evaluation init
  obtain ⟨tv,advance⟩ := negatives_frame (clean.preserved wt) head
  have same := (observer_frame (clean.preserved (World.append wt tv)) last).2
  exact ⟨ext,by rw [same,advance,sym]⟩

end JsProof.Test262.TemporalStringOptionComposition
