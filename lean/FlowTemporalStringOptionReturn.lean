import FlowTemporalStringOptionValue

/-!
Only a normal result of ToString can run post-conversion checks.
The observer log is compared after projecting the emitted result.
The arithmetic and the helper's expected value are supplied by the
independent Computes judgment in Checked.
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

def finish (r : Realm) (p : TemporalStringOption.Program)
    (out : TemporalStringOption.Output) (j : ObjectId) (x : V) :
    ConversionResult → Code S Unit
  | (.normal y,log) =>
    seq (ensure (decide (p.bag.lookup y p.bag.field = some y))) <|
      seq (ensure (decide (Options.read (decide (p.plan.kind = .display)) y p.bag.field =
        .next))) <| seq (afterReads p j x p.plan.after) (report r p out log)
  | _ => .blocked "conversion failed before observer result"

def normal (r : Realm) (p : TemporalStringOption.Program) (out : TemporalStringOption.Output)
    (j : ObjectId) (x : V) : Code S Unit :=
  (convert p .observer j x).bind (finish r p out j x)

theorem normal_iff (ok : Strings.allowed p.reply = true)
    (source : rebase .observer x = Sample.observer.value) (vis : Visible w j p.bag x) :
    Flow.Runs sys (normal r p out j x) w () t ↔
      Accepted p.plan p.bag p.reply ∧ (∃ value, Emitted r w out value t) ∧
        Sample.observer.trace.map (diagnostic p.bag.field) = expected p.bag.field := by
  rw [normal,convert_iff ok source vis,Sample.completion,finish,test_step,
    decide_eq_true_eq,test_step,decide_eq_true_eq,seq_iff]
  constructor
  · rintro ⟨pre,got,key,yes,_,tail,output⟩
    obtain ⟨post,rfl⟩ := (after_iff vis).mp tail
    exact ⟨⟨pre,got,key,yes,post,rfl⟩,report_iff.mp output⟩
  · rintro ⟨h,result⟩
    exact ⟨h.prefixReads,h.observed,h.key,h.accepted,_,(after_iff vis).mpr ⟨h.postReads,rfl⟩,
      report_iff.mpr result⟩

def observer (strict : Bool) (r : Realm) (p : TemporalStringOption.Program)
    (a : Point) (arg : Option Point) (i : ObjectId) (args : List V)
    (out : TemporalStringOption.Output) : Code S Unit :=
  (entry strict r p a arg i args .observer).bind fun (j,x) => normal r p out j x

theorem observer_iff (clean : Clear r w) (ctx : Bound r w p a arg i args)
    (h : Checked p m u a arg out) :
    Flow.Runs sys (observer strict r p a arg i args out) w () t ↔
      Returns strict r p a arg i args m u out w t := by
  rw [observer,continue_iff (next := normal r p out)
    (R := fun v t => Accepted p.plan p.bag p.reply ∧ (∃ value, Emitted r v out value t) ∧
        Sample.observer.trace.map (diagnostic p.bag.field) = expected p.bag.field) clean ctx]
  · constructor
    · rintro ⟨_,entry,converted,⟨_,made⟩,log⟩
      exact ⟨⟨_,_,entry,converted,made,h.evaluation⟩,log⟩
    · intro got
      obtain ⟨_,_,entry,converted,made,_⟩ := got.body
      exact ⟨_,entry,converted,⟨_,made⟩,got.events⟩
  · intro v j x opened vis
    exact normal_iff h.order.text (origin opened) vis

theorem observer_frame (clean : Clear r w)
    (h : Returns strict r p a arg i args m u out w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨_,_,entry,_,made,_⟩ := h.body
  obtain ⟨first,sym⟩ := entry_frame clean entry
  obtain ⟨next,last⟩ := emitted_frame made
  exact ⟨World.append first next,last.trans sym⟩

end JsProof.Test262.TemporalStringOptionComposition
