import Test262FunctionThisFrames

/-! Evaluate each query against the same freshly returned receiver.
OrdinaryHasInstance and the constructor property read remain distinct
operations. A primitive preserves exact identity in the strict body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionThis
open Objects
open ForwardFailure (Home)
open DescriptorScripts (Store V)

structure ClassRef where
  home : Home
  family : Family
  deriving Repr, Lean.ToExpr

def ClassRef.ref (r : ClassRef) : V := .object (ctor r.home r.family)

inductive Query where
  | identity (r : Home)
  | member (cls : ClassRef) (expected : Bool)
  | pair (declared tested : ClassRef)
  deriving Repr, Lean.ToExpr

structure Event where
  expression : Expression
  query : Query
  deriving Repr, Lean.ToExpr

inductive Program where
  | localFunction (event : Event)
  | childFunction (events : List Event)
  deriving Repr, Lean.ToExpr

def membership (h : Store) (v : V) (ref : ClassRef) (expected : Bool) : Option Store := do
  let (.normal b,t) ← HasInstance.run operators h ref.ref v | none
  guard (decide (b = expected))
  return t

def matchesQuery (h : Store) (v : V) : Query → Option Store
  | .identity r => do
    guard (Test262.Properties.same v (.object (global r)))
    return h
  | .member cls wanted => membership h v cls wanted
  | .pair declared tested => do
    let .object i := v | none
    let observed ← BoundInvocation.read h i constructorKey
    guard (Test262.Properties.same observed declared.ref)
    membership h v tested true

def Observed (h : Store) (v : V) (t : Store) : Query → Prop
  | .identity r => v = .object (global r) ∧ t = h
  | .member cls wanted => HasInstance.ResultOf operators h cls.ref v (.normal wanted,t)
  | .pair declared tested =>
    (∃ i, v = .object i ∧ BoundInvocation.read h i constructorKey = some declared.ref) ∧
      HasInstance.ResultOf operators h tested.ref v (.normal true,t)

theorem checked_member {h v cls expected t}
    (ok : membership h v cls expected = some t) :
    HasInstance.ResultOf operators h cls.ref v (.normal expected,t) := by
  obtain ⟨⟨r,_⟩,got,more⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | normal b =>
    obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp more
    cases eq
    cases of_decide_eq_true yes
    exact HasInstance.run_iff.mp got
  | _ => cases more

theorem checked_query {h v q t} (ok : matchesQuery h v q = some t) :
    Observed h v t q := by
  cases q with
  | identity =>
    obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp ok
    cases eq
    exact ⟨(Test262.Properties.same_iff _ _).mp yes,rfl⟩
  | member => exact checked_member ok
  | pair declared tested =>
    cases v with
    | object i =>
      obtain ⟨observed,read,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨yes,done⟩ := DescriptorScripts.guard_then.mp rest
      have eq := (Test262.Properties.same_iff _ _).mp yes
      rw [eq] at read
      exact ⟨⟨i,rfl,read⟩,checked_member done⟩
    | _ => cases ok

def run (r : Home) (strict : Bool) (h : Store) : List Event → Option Store
  | [] => some h
  | e::es => do
    let (.normal v,t) ← call r strict h e.expression | none
    let after ← matchesQuery t v e.query
    run r strict after es

inductive Completed (r : Home) (strict : Bool) : Store → List Event → Store → Prop where
  | done : Completed r strict h [] h
  | next : Bound r strict h e.expression v s → Observed s v t e.query →
      Completed r strict t es u → Completed r strict h (e::es) u

theorem completed {r strict h es t} (ok : run r strict h es = some t) :
    Completed r strict h es t := by
  induction es generalizing h with
  | nil => cases ok; exact .done
  | cons e es ih =>
    obtain ⟨⟨result,s⟩,invoked,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal v =>
      obtain ⟨t,obs,tail⟩ := Assign.bind_some_iff.mp rest
      exact .next (entered invoked) (checked_query obs) (ih tail)
    | _ => cases rest

def check (remote : Bool) : Program → Bool
  | .childFunction es => remote && !es.isEmpty && (run .other false initial es).isSome
  | .localFunction e => !remote && (run .here true initial [e]).isSome

def Verified (remote strict : Bool) : Program → Prop
  | .childFunction es => remote = true ∧ es.isEmpty = false ∧
    ∃ t, Completed .other false initial es t
  | .localFunction e => remote = false ∧ strict = true ∧
    ∃ t, Completed .here strict initial [e] t

theorem verified {remote strict p} (ok : check remote p = true)
    (enabled : remote = true ∨ strict = true) : Verified remote strict p := by
  cases p with
  | localFunction e =>
    obtain ⟨same,ran⟩ := Bool.and_eq_true_iff.mp ok
    rw [Bool.not_eq_true'] at same
    rcases enabled with other | rfl
    · rw [same] at other; cases other
    cases hit : run .here true initial [e] with
    | none => rw [hit] at ran; cases ran
    | some t => exact ⟨same,rfl,t,completed hit⟩
  | childFunction es =>
    obtain ⟨both,ran⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨r,seen⟩ := Bool.and_eq_true_iff.mp both
    rw [Bool.not_eq_true'] at seen
    cases hit : run .other false initial es with
    | none => rw [hit] at ran; cases ran
    | some t => exact ⟨r,seen,t,completed hit⟩

end JsProof.Test262.FunctionThis
