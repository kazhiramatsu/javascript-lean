import Test262ChainFlowStep

/-!
The operational relation accounts for every link, preserving the heap on abrupt completion. A nullish base suppresses all ungrouped suffix effects. Grouping keeps a property reference but ends suppression of subsequent ordinary links.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)

variable {S I A : Type}

def run (ops : Ops S I A) (h : Heap S) (p : Place) :
    List (Link I A) → Option (Outcome S V)
  | [] => load ops h p
  | l::ls => chain (step ops h p l) fun q t => run ops t q ls

inductive Runs (ops : Ops S I A) :
    Heap S → Place → List (Link I A) → Outcome S V → Prop where
  | last (value : load ops h p = some out) : Runs ops h p [] out
  | failed (atLink : Step ops h p l (.typeError,t)) :
      Runs ops h p (l::ls) (.typeError,t)
  | thrown (atLink : Step ops h p l (.throwValue e,t)) :
      Runs ops h p (l::ls) (.throwValue e,t)
  | next (atLink : Step ops h p l (.normal q,t)) (tail : Runs ops t q ls out) :
      Runs ops h p (l::ls) out

theorem run_iff {ops : Ops S I A} {h p ls out} :
    run ops h p ls = some out ↔ Runs ops h p ls out := by
  induction ls generalizing h p out with
  | nil => exact ⟨Runs.last,fun ok => by cases ok; assumption⟩
  | cons l ls ih =>
    rw [run,chain_iff (fun q t z => ih (h := t) (p := q) (out := z))]
    constructor
    · intro history
      cases history with
      | failed one => exact .failed (step_iff.mp one)
      | thrown one => exact .thrown (step_iff.mp one)
      | normal one rest => exact .next (step_iff.mp one) rest
    · intro history
      cases history with
      | failed one => exact .failed (step_iff.mpr one)
      | thrown one => exact .thrown (step_iff.mpr one)
      | next one rest => exact .normal (step_iff.mpr one) rest

theorem Runs.unique {ops : Ops S I A} {h p ls a b}
    (first : Runs ops h p ls a) (second : Runs ops h p ls b) : a = b :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

def continuous : List (Link I A) → Bool
  | [] => true
  | .group :: _ => false
  | .next .. :: xs => continuous xs

theorem after_cut (ops : Ops S I A) (h : Heap S) {ls}
    (openChain : continuous ls = true) :
    run ops h .cut ls = some (.normal .undef,h) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | group => cases openChain
    | next _ _ => exact ih openChain

theorem skipped {ops : Ops S I A} {h t p v}
    (got : load ops h p = some (.normal v,t)) (empty : nullish v = true)
    (action : Action I A) {ls} (openChain : continuous ls = true) :
    run ops h p (.next true action::ls) = some (.normal .undef,t) := by
  rw [run,step]
  cases short : p.cutOff with
  | true =>
    cases p <;> try cases short; done
    cases got
    exact after_cut ops _ openChain
  | false =>
    change chain (chain (load ops h p) _) _ = _
    rw [got]
    change chain (if true && nullish v then some (.normal .cut,t) else perform ops p v t action) _ = _
    rw [empty]
    exact after_cut ops _ openChain

theorem propagated {ops : Ops S I A} {h t p v}
    (got : load ops h p = some (.throwValue v,t)) (optional : Bool)
    (action : Action I A) (rest : List (Link I A)) :
    run ops h p (.next optional action::rest) = some (.throwValue v,t) := by
  rw [run,step]
  cases short : p.cutOff with
  | true => cases p <;> cases short <;> cases got
  | false =>
    change chain (chain (load ops h p) _) _ = _
    rw [got]
    rfl

theorem group_reference (ops : Ops S I A) (h : Heap S) (base name receiver : V)
    (ls : List (Link I A)) :
    run ops h (.property base name receiver) (.group::ls) =
      run ops h (.property base name receiver) ls := rfl

theorem group_after_cut (ops : Ops S I A) (h : Heap S) (ls : List (Link I A)) :
    run ops h .cut (.group::ls) = run ops h (.value .undef) ls := rfl

theorem call_receiver {ops : Ops S I A} {h t u base name receiver f a args}
    (getter : ops.read h base name receiver = some (.normal f,t))
    (actual : ops.arguments t a = some (.normal args,u))
    (present : nullish f = false) (optional : Bool) :
    run ops h (.property base name receiver) [.next optional (.apply a)] =
      ops.invoke u f receiver args := by
  rw [run,step]
  change chain (chain (ops.read h base name receiver) _) _ = _
  rw [getter]
  change chain (if optional && nullish f then some (.normal .cut,t)
    else perform ops _ f t (.apply a)) _ = _
  rw [present,Bool.and_false]
  change chain (chain (ops.arguments t a) _) _ = _
  rw [actual]
  change chain (chain (ops.invoke u f receiver args) _) _ = _
  cases ops.invoke u f receiver args with
  | none => rfl
  | some step => obtain ⟨c,_⟩ := step; cases c <;> rfl

end JsProof.Test262.ChainFlow
