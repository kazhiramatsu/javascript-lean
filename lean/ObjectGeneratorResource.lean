import ObjectResourceUse
import ObjectResourceDrain
import ObjectResourceSuspend

/-!
A generator frame owns a lexical disposable resource stack. This
projection follows one captured call through any number of suspensions,
exits and repeated requests. It is independent of later changes to
the property used by GetDisposeMethod. The actual call and any await
it entails belong to the caller of take.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Generator.Scope
open Resources

inductive Boundary where
  | suspendYield | suspendAwait | leave
  deriving Repr, DecidableEq

structure Saved where
  kind : Resources.Kind
  entry : Entry
  deriving Repr, DecidableEq

variable {S : Type}

def enter (ops : Lookup S) (k : Resources.Kind) (i : ObjectId) (h : State S) :
    Option (Saved × State S) := do
  let (.normal (some e),t) ← select ops k (.object i) h | none
  return (⟨k,e⟩,t)

theorem captured {ops : Lookup S} {k i f h t}
    (ok : Fetched ops k i h (.normal (some f),t)) :
    enter ops k i h = some (⟨k,.use f i⟩,t) := by
  rw [enter,chosen ok];rfl

theorem adapted {ops : Lookup S} {i f h u t}
    (skip : Fetched ops .async i h (.normal none,u))
    (ok : Fetched ops .sync i u (.normal (some f),t)) :
    enter ops .async i h = some (⟨.async,.wrapped f i⟩,t) := by
  rw [enter,fallback skip ok];rfl

def Saved.target (s : Saved) : Option Invocation :=
  match s.kind with
  | .sync => syncCall s.entry
  | .async =>
    match next {todo:=[s.entry]} with
    | .call method _ _ => some method
    | _ => none

theorem direct (f i : ObjectId) (k : Resources.Kind) :
    Saved.target ⟨k,.use f i⟩ = some ⟨f,.object i,[]⟩ := by
  cases k <;> rfl

theorem wrapped (f i : ObjectId) :
    Saved.target ⟨.async,.wrapped f i⟩ = some ⟨f,.object i,[]⟩ := rfl

def take (s : Option Saved) : Boundary → Option (Option Invocation × Option Saved)
  | .suspendYield | .suspendAwait => some (none,s)
  | .leave => match s with
    | none => some (none,none)
    | some f => do return (some (← f.target),none)

def trace (s : Option Saved) : List Boundary → Option (List Invocation × Option Saved)
  | [] => some ([],s)
  | b::bs => do
    let (current,t) ← take s b
    let (rest,last) ← trace t bs
    return (List.append current.toList rest,last)

theorem closed (bs : List Boundary) : trace none bs = some ([],none) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [trace,take,Option.bind_eq_bind,Option.bind_some,ih] <;> rfl

theorem suspended (bs : List Boundary) (ok : Boundary.leave ∉ bs)
    (tail : List Boundary) (s : Option Saved) :
    trace s (bs ++ tail) = trace s tail := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have more : Boundary.leave ∉ bs := fun h => ok (.tail _ h)
    have rest := ih more
    cases b with
    | leave => exact False.elim (ok (.head _))
    | suspendYield | suspendAwait =>
      simp only [List.cons_append,trace,take,Option.bind_eq_bind,Option.bind_some,rest]
      cases trace s tail <;> rfl

theorem retained (bs : List Boundary) (ok : Boundary.leave ∉ bs) (s : Option Saved) :
    trace s bs = some ([],s) := by
  rw [← List.append_nil bs,suspended bs ok];rfl

theorem once {s m} (registered : Saved.target s = some m)
    (before after : List Boundary) (live : Boundary.leave ∉ before) :
    trace (some s) (before ++ .leave::after) = some ([m],none) := by
  rw [suspended before live]
  simp only [trace,take,registered,Option.bind_eq_bind,Option.bind_some]
  change (trace none after >>= _) = _
  rw [closed];rfl

end JsProof.Objects.Generator.Scope
