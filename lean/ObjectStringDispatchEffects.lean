import ObjectStringTransition
import ObjectStringDispatchLaws

/-! Extend the heap relation for conversions to a whole protocol call.
It suffices to supply a frame for primitive GetV in addition to the
ordinary property, callback and IsRegExp effects. The result holds for
returns, thrown values, TypeError and missing symbol methods. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol
variable {S : Type}

structure Preserves (ops : Ops S) (R : Heap S → Heap S → Prop) : Prop extends
    toStrings : Strings.Tracks ops.strings R where
  primitive : ∀ {h v k out}, ops.primitiveGet h v k = some out → R h out.2

variable {ops : Ops S} {R : Heap S → Heap S → Prop} {h : Heap S} {out : Result S}
  {a : Input} {v : Value}

theorem Preserves.chain (law : Preserves ops R)
    {A : Type} {src : Option (Outcome S A)} {next : A → Heap S → Result S → Prop}
    (first : ∀ res, src = some res → R h res.2)
    (second : ∀ x t, next x t out → R t out.2)
    (proof : Then src next out) : R h out.2 := by
  cases proof with
  | error step | raised step => exact first _ step
  | normal step rest => exact law.compose (first _ step) (second _ _ rest)

theorem Preserves.fetched (law : Preserves ops R) (proof : Fetched ops a h out) : R h out.2 := by
  refine law.chain ?_ ?_ proof
  · intro result step
    cases eq : a.pattern with
    | object i => rw [getV,eq] at step;exact law.read step
    | primitive | symbol => rw [getV,eq] at step;exact law.primitive step
  · intro fn t invoked
    cases invoked with
    | absent | invalid => exact law.same _
    | called _ _ call => exact law.invoke call

theorem Preserves.rendered (law : Preserves ops R) (proof : Rendered ops a v h out) : R h out.2 := by
  rw [Rendered] at proof
  split at proof
  next => cases proof; exact law.same _
  next =>
    refine law.chain (fun _ step => law.coerced (coerce_iff.mp step)) ?_ proof
    intro text t inspected
    rw [Inspected] at inspected
    split at inspected
    next => exact law.fetched inspected
    next => cases inspected; exact law.same _

theorem Preserves.guarded (law : Preserves ops R) (proof : Guarded ops a i flag h out) :
    R h out.2 := by
  rw [Guarded] at proof
  split at proof
  next => exact law.chain (fun _ step => law.read step) (fun _ _ => law.rendered) proof
  next => exact law.fetched proof

theorem Preserves.executed (law : Preserves ops R) (proof : Executed ed ops a h out) :
    R h out.2 := by
  rw [Executed] at proof
  split at proof
  next => cases proof; exact law.same _
  next =>
    split at proof
    next =>
      cases eq : a.pattern with
      | object i =>
        rw [Ready,eq] at proof
        dsimp only at proof
        split at proof
        next => exact law.chain (fun _ step => law.regexp step) (fun _ _ => law.guarded) proof
        next => exact law.fetched proof
      | primitive | symbol => rw [Ready,eq] at proof;exact law.fetched proof
    next => cases proof; exact law.same _

end JsProof.Objects.Strings.Protocol
