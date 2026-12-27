import Test262ClassBindingsInvoke

/-!
Observe both operands of SameValue. The single class constructor and
the single fresh Test262Error are stable identities. Arbitrary closure
identity comparisons are outside this projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def same : V → V → Bool
  | .scalar v,.scalar w => Harness.same v w
  | .constructor,.constructor | .errorObject,.errorObject => true
  | _,_ => false

theorem identical {a b} (ok : same a b = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact False.elim (Bool.false_ne_true ok)
    | exact congrArg V.scalar ((Harness.same_iff ..).mp ok)

inductive Observation where
  | same (a b : V)
  | typeError
  | referenceError
  deriving Repr

structure Entry where
  state : State
  event : Option Observation

def Post.run (s : State) : Post → Option Entry
  | .alias x term => do
    let v ← term.eval s
    return ⟨← s.bind x v,none⟩
  | .write x v => do return ⟨← s.bind x (.scalar v),none⟩
  | .call source => do
    let (.value _,t) ← source.invoke s | none
    return ⟨t,none⟩
  | .same left right => do
    let a ← left.eval s
    let b ← right.eval s
    if ClassBindings.same a b then return ⟨s,some (.same a b)⟩
    none
  | .throws source => do
    let (.typeError,t) ← source.invoke s | none
    return ⟨t,some .typeError⟩

inductive Observed (s : State) : Post → Entry → Prop where
  | alias : Term.eval s term = some v → s.bind x v = some t →
      Observed s (.alias x term) ⟨t,none⟩
  | write : s.bind x (.scalar v) = some t → Observed s (.write x v) ⟨t,none⟩
  | call : Path.invoke s path = some (.value v,t) → Observed s (.call path) ⟨t,none⟩
  | same : Query.eval s left = some v → Query.eval s right = some v →
      Observed s (.same left right) ⟨s,some (.same v v)⟩
  | throws : Path.invoke s path = some (.typeError,s) →
      Selected s path ⟨.inside,.write x v⟩ → s.inner = some x → s.ready = true →
      Observed s (.throws path) ⟨s,some .typeError⟩

theorem observed {s post event} (ok : Post.run s post = some event) : Observed s post event := by
  cases post with
  | alias =>
    rw [Post.run] at ok
    obtain ⟨_,seen,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,bound,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .alias seen bound
  | write =>
    rw [Post.run] at ok
    obtain ⟨_,bound,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .write bound
  | call =>
    rw [Post.run] at ok
    obtain ⟨pair,did,ok⟩ := Defaults.splitBind ok
    split at ok
    · cases ok; exact .call did
    · cases ok
  | same =>
    rw [Post.run] at ok
    obtain ⟨_,left,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,right,ok⟩ := Defaults.splitBind ok
    split at ok
    · rename_i good
      cases ok
      cases identical good
      exact .same left right
    · cases ok
  | throws =>
    rw [Post.run] at ok
    obtain ⟨pair,raised,ok⟩ := Defaults.splitBind ok
    split at ok
    · cases ok
      obtain ⟨_,_,target,name,ready,rfl⟩ := invoked_error raised
      exact .throws raised target name ready
    · cases ok

structure ResultState where
  final : State
  events : List Observation

def posts (s : State) : List Post → Option ResultState
  | [] => some ⟨s,[]⟩
  | step :: rest => do
    let item ← step.run s
    let result ← posts item.state rest
    return ⟨result.final,item.event.toList ++ result.events⟩

inductive AllObserved : State → List Post → ResultState → Prop where
  | done : AllObserved s [] ⟨s,[]⟩
  | next {item : Entry} {next : ResultState} : Observed s step item →
      AllObserved item.state rest next →
      AllObserved s (step::rest) ⟨next.final,item.event.toList ++ next.events⟩

theorem all_observed {s ps result} (ok : posts s ps = some result) : AllObserved s ps result := by
  induction ps generalizing s result with
  | nil => cases ok; exact .done
  | cons step rest ih =>
    rw [posts] at ok
    obtain ⟨item,did,ok⟩ := Defaults.splitBind ok
    obtain ⟨next,tail,ok⟩ := Defaults.splitBind ok
    cases ok
    exact .next (observed did) (ih tail)
end JsProof.Test262.ClassBindings
