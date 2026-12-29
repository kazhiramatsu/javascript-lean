import ObjectContract
import ObjectCallSequence

/-!
Composition at real call boundaries. The target includes its receiver.
An argument can emit any finite number of values, including no values
for an empty spread. A later effect reads the state left by the earlier
one. The concrete call operation decides whether the target is callable
only after successful argument evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Logic

open CallSequence (Argument Target Collected Dispatched)
open Invocation (Operations)

variable {W S A B : Type}

/-- A normal exit must establish the continuation's precondition.
The final contract accounts for both sorts of exception immediately. -/
def intermediate (ok : A → W → Prop) (out : Post W B) : Post W A
  | .normal a => ok a
  | .typeError => out .typeError
  | .throwValue e => out (.throwValue e)

theorem Triple.follow {pre : W → Prop} {x : Action W A} {k : A → Action W B}
    {ok : A → W → Prop} {out : Post W B}
    (head : Triple pre x (intermediate ok out)) (rest : ∀ a, Triple (ok a) (k a) out) :
    Triple pre (Logic.bind x k) out :=
  head.bind rest (fun _ h => h) (fun _ _ h => h)

theorem wp.same {x y : Action W A} {s : W} {post : Post W A}
    (eq : x s = y s) : wp x post s ↔ wp y post s := by
  unfold wp
  rw [eq]

theorem bind_chain (x : Action (Heap S) A) (k : A → Action (Heap S) B) (h : Heap S) :
    bind x k h = Compound.chain (x h) k := by
  unfold bind Compound.chain
  cases x h with
  | none => rfl
  | some out => obtain ⟨c,t⟩ := out; cases c <;> rfl

def arguments (pre : List Value) (xs : List (Argument S)) : Action (Heap S) (List Value) :=
  fun h => CallSequence.collect h pre xs

def invoke (ops : Operations S) (target : Target) (vs : List Value) : Action (Heap S) Value :=
  fun h => Invocation.apply ops h target.receiver vs target.fn

def call (ops : Operations S) (x : Action (Heap S) Target) (xs : List (Argument S)) :
    Action (Heap S) Value := fun h => CallSequence.dispatch ops h x xs

variable {h : Heap S} {pre : List Value} {xs ys : List (Argument S)}
  {x : Action (Heap S) Target} {ops : Operations S}
  {p : Heap S → Prop} {q : Post (Heap S) Value}

theorem arguments_cons (a : Argument S) :
    arguments pre (a::xs) h =
      bind a (fun vs => arguments (pre ++ vs) xs) h := by
  rw [bind_chain,arguments,CallSequence.collect]
  rfl

theorem arguments_append :
    arguments pre (xs ++ ys) h =
      bind (arguments pre xs) (fun vs => arguments vs ys) h := by
  induction xs generalizing pre h with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,arguments_cons]
    have first : arguments pre (a::xs) h =
        bind a (fun vs => arguments (pre ++ vs) xs) h := arguments_cons a
    unfold bind
    rw [first]
    unfold bind
    cases a h with
    | none => rfl
    | some out =>
      obtain ⟨c,t⟩ := out
      cases c with
      | normal vs => exact ih (h := t) (pre := pre ++ vs)
      | typeError | throwValue => rfl

theorem Triple.arguments_append {ok : List Value → Heap S → Prop}
    {post : Post (Heap S) (List Value)}
    (head : Triple p (arguments pre xs) (intermediate ok post))
    (rest : ∀ vs, Triple (ok vs) (arguments vs ys) post) :
    Triple p (arguments pre (xs ++ ys)) post := by
  intro u valid
  exact (wp.same Logic.arguments_append).mpr (head.follow (k := fun vs => arguments vs ys) rest u valid)

theorem call_eq :
    call ops x xs h = bind x (fun t => bind (arguments [] xs) (invoke ops t)) h := by
  rw [call,CallSequence.dispatch,← bind_chain]
  unfold bind
  cases x h with
  | none => rfl
  | some out =>
    obtain ⟨c,u⟩ := out
    cases c with
    | typeError | throwValue => rfl
    | normal t => exact (bind_chain (arguments [] xs) (invoke ops t) u).symm

theorem Triple.call {found : Target → Heap S → Prop}
    {ready : Target → List Value → Heap S → Prop}
    (target : Triple p x (intermediate found q))
    (args : ∀ t, Triple (found t) (arguments [] xs) (intermediate (ready t) q))
    (body : ∀ t vs, Triple (ready t vs) (invoke ops t vs) q) :
    Triple p (Logic.call ops x xs) q := by
  intro u valid
  apply (wp.same call_eq).mpr
  exact target.follow (k := fun t => Logic.bind (arguments [] xs) (invoke ops t))
    (fun t => (args t).follow (k := invoke ops t) (body t)) u valid

theorem call_iff : Triple p (call ops x xs) q ↔
    ∀ u, p u → ∃ c v, Dispatched ops u x xs (c,v) ∧ q c v := by
  constructor
  · intro contract u pre
    obtain ⟨c,v,eq,out⟩ := contract u pre
    exact ⟨c,v,CallSequence.dispatch_iff.mp eq,out⟩
  · intro semantic u pre
    obtain ⟨c,v,run,out⟩ := semantic u pre
    exact ⟨c,v,CallSequence.dispatch_iff.mpr run,out⟩

end JsProof.Objects.Logic
