import FlowTemporalIncrementDispatch

/-!
One iteration starts from the actual heap length and carries the
new options object's address through receiver validation. On rejection
the fresh RangeError is checked against the realm's constructor.
The frame fact needed by the next iteration is derived from these steps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


open TemporalInvalidComposition (gate gate_step catchRange catch_iff)

def invoke (strict : Bool) (global : Object) (r : Realm)
    (p : TemporalIncrement.Program) (ids : Ids) (e : TemporalIncrement.Expr) : Code S Unit :=
  .read fun w =>
    let j := w.heap.nodes.length
    seq (resolve strict global r p ids.receiver) <|
      (literal r p.layout ids.source e).bind fun x =>
        seq (gate p.site ids.receiver (args p ids j)) <|
        seq (convert r p ids) <|
        seq (order p) <|
        seq (read r j x p.reads) (catchRange r)

theorem invoke_iff (pre : Context r w p ids) :
    Runs sys (invoke strict global r p ids e) w () t ↔ Invoke strict r p ids e w t := by
  rw [invoke,Runs.read_iff]
  dsimp only
  rw [test resolve_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨found,fn,prop⟩,x,u,opts,run⟩
    rw [gate_step,seq_iff] at run
    obtain ⟨enter,mid,converted,after⟩ := run
    rw [test order_iff,test read_iff,catch_iff] at after
    exact ⟨x,u,mid,found,fn,prop,(literal_iff pre.options).mp opts,enter,
      convert_iff.mp converted,after.1,after.2.1,after.2.2⟩
  · rintro ⟨x,u,mid,attempt⟩
    refine ⟨⟨attempt.resolved,attempt.callable,attempt.property⟩,
      x,u,(literal_iff pre.options).mpr attempt.options,?_⟩
    rw [gate_step,seq_iff]
    refine ⟨attempt.enter,mid,convert_iff.mpr attempt.convert,?_⟩
    rw [test order_iff,test read_iff,catch_iff]
    exact ⟨attempt.order,attempt.observed,attempt.caught⟩

theorem invoke_frame (pre : Context r w p ids) (invoked : Invoke strict r p ids e w t) :
    w.extendsHeap t := by
  obtain ⟨x,u,mid,step⟩ := invoked
  have before := World.append (literal_frame pre.options step.options) (convert_frame step.convert)
  obtain ⟨_,raised,_⟩ := step.caught
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact World.append before (World.push_state mid (TemporalInvalid.rangeObject r) none).2.2.2

theorem rejection (pre : Context r w p ids)
    (run : Trace (invoke strict global r p ids e) w () t) :
    ∃ x, ∃ u mid : World S, e.eval = some x ∧ u.heap.node w.heap.nodes.length =
      some (bag r p.layout ids.date x) ∧
      Fetch mid w.heap.nodes.length .roundingIncrement (.primitive (.number x)) ∧
      Increment.Evaluates (some x) none ∧
      mid.heap.node mid.heap.nodes.length = none ∧
      t.heap.node mid.heap.nodes.length = some (TemporalInvalid.rangeObject r) ∧
      Context r t p ids := by
  have invoked := (invoke_iff pre).mp (trace_iff.mp run)
  have frame := invoke_frame pre invoked
  obtain ⟨x,u,mid,step⟩ := invoked
  obtain ⟨_,_,val,_⟩ := step.options.evaluated
  obtain ⟨i,raised,fresh,node,_⟩ := step.caught
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact ⟨x,u,mid,eval_iff.mpr val,step.options.result,step.observed.invalid.1,step.observed.invalid.2,
    fresh,node,pre.preserved frame⟩

end JsProof.Test262.TemporalIncrementComposition
