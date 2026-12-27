import Test262ProxyEffectsObserve

/-!
Assertions consume the state left by the operation, even after catching an
exception. The other binding in a two-target Script has its own extensibility bit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Action := List Event × World

def step (h : World) : Command → Option Action
  | .update cs => do return ([],← h.change cs)
  | .preventOther => some ([],{h with otherClosed := true})
  | .save x op => do
    let none := h.saved | none
    let (.normal value,t) ← invoke h op | none
    return ([],{t with saved := some (x,value)})
  | .observe expr test => do
    let (result,t) ← evaluate h expr
    let ev ← observe result test
    return ([ev],t)

inductive Step (h : World) : Command → Action → Prop where
  | update : h.change cs = some t → Step h (.update cs) ([],t)
  | preventOther : Step h .preventOther ([],{h with otherClosed := true})
  | save : h.saved = none → Invokes h op (.normal v,t) →
    Step h (.save x op) ([],{t with saved := some (x,v)})
  | observe : Evaluates h expr (result,t) → Observed result test ev →
    Step h (.observe expr test) ([ev],t)

theorem step_iff {h c out} : step h c = some out ↔ Step h c out := by
  constructor
  · intro ok
    cases c with
    | update =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .update hit
    | preventOther => cases ok; exact .preventOther
    | save =>
      rw [step] at ok
      cases unused : h.saved with
      | some _ => rw [unused] at ok; cases ok
      | none =>
        rw [unused] at ok
        obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
        cases result with
        | normal => cases ok; exact .save unused (invoke_iff.mp ran)
        | typeError | throwValue => cases ok
    | observe =>
      rw [step] at ok
      obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨ev,seen,ok⟩ := unpack ok
      cases ok; exact .observe (evaluate_iff.mp ran) (observe_iff.mp seen)
  · intro ran
    cases ran with
    | update hit => rw [step]; exact repack hit rfl
    | preventOther => rfl
    | save unused hit => rw [step,unused]; exact repack (invoke_iff.mpr hit) rfl
    | observe seen known =>
      rw [step]
      refine repack (evaluate_iff.mpr seen) ?_
      exact repack (observe_iff.mpr known) rfl

def execute : World → List Command → Option Action
  | s,[] => some ([],s)
  | s,c :: rest => do
    let (es,t) ← step s c
    let (tail,out) ← execute t rest
    return (es ++ tail,out)

inductive Ran : World → List Command → Action → Prop where
  | done : Ran s [] ([],s)
  | more : Step s c (es,t) → Ran t cs (tail,out) → Ran s (c :: cs) (es ++ tail,out)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro ok
    induction cs generalizing s out with
    | nil => cases ok; exact .done
    | cons c rest ih =>
      rw [execute] at ok
      obtain ⟨⟨es,t⟩,ran,ok⟩ := unpack ok
      obtain ⟨⟨tail,r⟩,done,ok⟩ := unpack ok
      cases ok
      exact .more (step_iff.mp ran) (ih done)
  · intro ran
    induction ran with
    | done => rfl
    | more step' _ ih =>
      rw [execute]
      refine repack (step_iff.mpr step') ?_
      exact repack ih rfl

theorem Ran.unique {s cs a b} (left : Ran s cs a) (right : Ran s cs b) :
    a = b := Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))
end JsProof.Test262.ProxyEffects
