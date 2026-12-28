import ObjectInvoke
import ObjectCompound

/-!
ECMA-262 (2025) §§13.3.6.1–2 and 13.3.8.1. EvaluateCall for ordinary non-tail calls with stateful argument expressions. A spread supplies a list of values, an ordinary argument a singleton. Unsupported operations return none. Abrupt completions retain the original reason and the most recent heap. Direct eval and tail transfer require their own handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Objects.CallSequence
open Compound (chain Flow chain_iff)
open Invocation (Operations Applied apply_iff)

-- The function value and receiver are captured before evaluation of
-- the first argument. The receiver can be a WithBaseObject.
structure Target where
  fn : Value
  receiver : Value
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Action (S A : Type) := Heap S → Option (Outcome S A)
abbrev Argument (S : Type) := Action S (List Value)

variable {S : Type}

def single (x : Action S Value) : Argument S :=
  fun h => chain (x h) fun v t => some (.normal [v],t)

def reference (x : Action S Value) (receiver : Value) : Action S Target :=
  fun h => chain (x h) fun v t => some (.normal ⟨v,receiver⟩,t)

def member (ops : Operations S) (base : Value) (key : Key) : Action S Target :=
  reference (fun h => Invocation.getV ops h base key) base

def collect (h : Heap S) (pre : List Value) :
    List (Argument S) → Option (Outcome S (List Value))
  | [] => some (.normal pre,h)
  | x::xs => chain (x h) fun vs t => collect t (pre ++ vs) xs

inductive Collected : Heap S → List Value → List (Argument S) → Outcome S (List Value) → Prop
  | done : Collected h pre [] (.normal pre,h)
  | failed {a : Argument S} : a h = some (.typeError,t) →
      Collected h pre (a::xs) (.typeError,t)
  | thrown {a : Argument S} : a h = some (.throwValue e,t) →
      Collected h pre (a::xs) (.throwValue e,t)
  | next {a : Argument S} : a h = some (.normal vs,t) →
      Collected t (pre ++ vs) xs out → Collected h pre (a::xs) out

variable {h t u : Heap S} {pre vs : List Value} {args : List (Argument S)}
   {out : Outcome S (List Value)} {x : Action S Target} {result : Outcome S Value}
   {ops : Operations S} {target : Target}

theorem collect_iff : collect h pre args = some out ↔ Collected h pre args out := by
  induction args generalizing h pre out with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro steps; cases steps; rfl
  | cons a as ih =>
    rw [collect,chain_iff (next:=fun ws s r => Collected s (pre ++ ws) as r)
      (fun _ _ _ => ih)]
    constructor
    · intro step
      cases step with
      | failed bad => exact .failed bad
      | thrown thrown => exact .thrown thrown
      | normal done more => exact .next done more
    · intro step
      cases step with
      | failed bad => exact .failed bad
      | thrown thrown => exact .thrown thrown
      | next done more => exact .normal done more

theorem extend (head : Collected h pre args (.normal vs,t))
    (tail : Collected t vs rest out) : Collected h pre (args ++ rest) out := by
  induction args generalizing h pre with
  | nil => cases head; exact tail
  | cons _ _ ih =>
    cases head with
    | next step more => exact .next step (ih more)

theorem thrown_skips (head : Collected h pre args (.throwValue e,t))
    (rest : List (Argument S)) : Collected h pre (args ++ rest) (.throwValue e,t) := by
  induction args generalizing h pre with
  | nil => cases head
  | cons _ _ ih =>
    cases head with
    | thrown step => exact .thrown step
    | next step more => exact .next step (ih more)

theorem error_skips (head : Collected h pre args (.typeError,t))
    (rest : List (Argument S)) : Collected h pre (args ++ rest) (.typeError,t) := by
  induction args generalizing h pre with
  | nil => cases head
  | cons _ _ ih =>
    cases head with
    | failed step => exact .failed step
    | next step more => exact .next step (ih more)

def dispatch (ops : Operations S) (h : Heap S) (x : Action S Target) (args : List (Argument S)) :=
  chain (x h) fun target t => chain (collect t [] args) fun values u =>
    Invocation.apply ops u target.receiver values target.fn

def Dispatched (ops : Operations S) (h : Heap S) (x : Action S Target)
    (args : List (Argument S)) (result : Outcome S Value) :=
  Flow (x h) (fun pair t actual => Flow (collect t [] args) (fun values u out =>
    Applied ops u pair.receiver values pair.fn out) actual) result

theorem dispatch_iff : dispatch ops h x args = some result ↔ Dispatched ops h x args result :=
  chain_iff fun _ _ _ => chain_iff fun _ _ _ => apply_iff

theorem deterministic {other} (a : Dispatched ops h x args result)
    (b : Dispatched ops h x args other) : result = other :=
  Option.some.inj ((dispatch_iff.mpr a).symm.trans (dispatch_iff.mpr b))

theorem invalid (read : x h = some (.normal target,t))
    (done : Collected t [] args (.normal vs,u))
    (bad : ∀ id, target.fn = .object id → ops.callable u id = false) :
    dispatch ops h x args = some (.typeError,u) :=
  dispatch_iff.mpr (.normal read (.normal (collect_iff.mpr done) (.invalid bad)))

theorem earlier (read : x h = some (.normal target,t))
    (prefixThrows : Collected t [] args (.throwValue e,u)) (rest : List (Argument S)) :
    dispatch ops h x (args ++ rest) = some (.throwValue e,u) :=
  dispatch_iff.mpr (.normal read (.thrown (collect_iff.mpr (thrown_skips prefixThrows rest))))

theorem evaluationStops (read : x h = some (.typeError,t))
    (ops : Operations S) (args : List (Argument S)) : dispatch ops h x args = some (.typeError,t) :=
  dispatch_iff.mpr (.failed read)

theorem receiver {id : ObjectId} (read : x h = some (.normal ⟨.object id,base⟩,t))
    (done : Collected t [] args (.normal vs,u)) (callable : ops.callable u id = true)
    (called : ops.call u id base vs = some result) : dispatch ops h x args = some result :=
  dispatch_iff.mpr (.normal read (.normal (collect_iff.mpr done) (.called callable called)))

theorem absent {args : List (Argument S)} (ops : Operations S) (missing : x h = none) :
    dispatch ops h x args = none := by rw [dispatch,missing]; rfl

end JsProof.Objects.CallSequence
