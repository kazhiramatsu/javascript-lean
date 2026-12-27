import Test262ProxyCallDispatch

/-!
Run all statements in order. Discarding an operation result preserves
the trap's writes and observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Action := List Event × World

def World.update (w : World) (s : StoreState) := {w with store := s}

def step (w : World) : Command → Option Action
  | .intro i => do return ([],w.update (← w.store.initial i))
  | .reset x a => do
    let v ← (topLevel w.store).evaluate a
    return ([],w.update (← w.store.assign x v))
  | .observe a => do return ([← observe (topLevel w.store) a],w)
  | .run req out => do
    let (v,es,t) ← dispatch w req
    let (tail,s) ← receive t v out
    return (es ++ tail,w.update s)

inductive Step (w : World) : Command → Action → Prop where
  | intro : w.store.initial i = some t → Step w (.intro i) ([],w.update t)
  | reset : (topLevel w.store).evaluate a = some v → w.store.assign x v = some t →
      Step w (.reset x a) ([],w.update t)
  | observe : Verified (topLevel w.store) a e → Step w (.observe a) ([e],w)
  | run : Dispatched w req (v,es,t) → Received t v out (tail,s) →
      Step w (.run req out) (es ++ tail,w.update s)

theorem step_iff {w c out} : step w c = some out ↔ Step w c out := by
  constructor
  · intro ok
    cases c with
    | intro =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .intro hit
    | reset =>
      rw [step] at ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .reset read hit
    | observe =>
      rw [step] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .observe (observe_iff.mp hit)
    | run =>
      rw [step] at ok
      obtain ⟨⟨_,_,_⟩,op,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,placed,ok⟩ := unpack ok
      cases ok; exact .run (dispatch_iff.mp op) (receive_iff.mp placed)
  · intro ok
    cases ok with
    | intro hit => rw [step]; exact repack hit rfl
    | reset read hit => rw [step]; refine repack read ?_; exact repack hit rfl
    | observe hit => rw [step]; exact repack (observe_iff.mpr hit) rfl
    | run op placed =>
      rw [step]; refine repack (dispatch_iff.mpr op) ?_; exact repack (receive_iff.mpr placed) rfl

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
end JsProof.Test262.ProxyCall
