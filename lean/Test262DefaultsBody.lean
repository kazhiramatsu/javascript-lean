import Test262DefaultsEnvironment

/-!
SameValue assertions observe primitive values through the shared
Test262 harness, or compare the identity of an allocated object.
An unsupported or false body assertion cannot discharge a surrounding
assert.throws. Only the initializer stage can supply an expected error.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

inductive Observed where
  | primitive (value : Datum)
  | object (name : String)
  deriving Repr, DecidableEq

def Item.view : Item → Observed
  | .obj name => .object name
  | .undef => .primitive .undef
  | .null => .primitive .null
  | .nan => .primitive (.number .nan)
  | .flag b => .primitive (.flag b)
  | .num n => .primitive (.number (.ofNat n))
  | .text t => .primitive (.text t)

def same : Observed → Observed → Bool
  | .primitive a, .primitive b => Harness.same a b
  | .object x, .object y => decide (x = y)
  | _,_ => false

theorem same_iff {x y} : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,Harness.same_iff,decide_eq_true_eq,
    Observed.primitive.injEq,Observed.object.injEq,Bool.false_eq_true,reduceCtorEq]

inductive Event where
  | same (seen : Observed)
  | caught (kind : Expected)
  deriving Repr, DecidableEq

def valueOf (env : Env) (x : Input) : Option Observed := do
  let .value d ← x.eval env | none
  return d.view

def Assertion.compare (e : Env) (a : Assertion) : Option Observed := do
  let x ← valueOf e a.left
  let y ← valueOf e a.right
  if same x y then return x
  else none

def Holds (e : Env) (a : Assertion) (v : Observed) : Prop :=
  valueOf e a.left = some v ∧ valueOf e a.right = some v

theorem held {e a v} (ok : Assertion.compare e a = some v) : Holds e a v := by
  rw [Assertion.compare] at ok
  obtain ⟨x,left,ok⟩ := splitBind ok
  obtain ⟨y,right,ok⟩ := splitBind ok
  change (if same x y then some x else none) = some v at ok
  split at ok
  · rename_i yes
    cases ok
    cases same_iff.mp yes
    exact ⟨left,right⟩
  · cases ok

def runBody (e : Env) : List Action → Option (List Event × Env)
  | [] => some ([],e)
  | .check a :: rest => do
    let v ← a.compare e
    let (events,final) ← runBody e rest
    return (.same v :: events,final)
  | .increment name :: rest => do
    let (.value _,next) ← e.bump name | none
    runBody next rest

inductive Ran : Env → List Action → List Event → Env → Prop where
  | done : Ran e [] [] e
  | asserted : Holds e a v → Ran e rest events final →
      Ran e (.check a :: rest) (.same v :: events) final
  | bumped : e.bump x = some (.value d,next) → Ran next rest events final →
      Ran e (.increment x :: rest) events final

theorem ran {e actions events final} (ok : runBody e actions = some (events,final)) :
    Ran e actions events final := by
  induction actions generalizing e events with
  | nil => cases ok; exact .done
  | cons a rest ih =>
    cases a with
    | check test =>
      rw [runBody] at ok
      obtain ⟨v,seen,ok⟩ := splitBind ok
      obtain ⟨⟨tail,next⟩,more,ok⟩ := splitBind ok
      cases ok
      exact .asserted (held seen) (ih more)
    | increment name =>
      rw [runBody] at ok
      obtain ⟨⟨out,next⟩,bump,ok⟩ := splitBind ok
      cases out with
      | raised _ => cases ok
      | value d => exact .bumped bump (ih ok)

theorem Ran.at_check {e before a after events final}
    (ok : Ran e (before ++ .check a :: after) events final) :
    ∃ mid first seen rest, Ran e before first mid ∧ Holds mid a seen ∧
      Ran mid after rest final ∧ events = first ++ .same seen :: rest := by
  induction before generalizing e events with
  | nil =>
    cases ok with
    | asserted check more => exact ⟨_,[],_,_,.done,check,more,rfl⟩
  | cons head before ih =>
    rw [List.cons_append] at ok
    cases ok with
    | asserted check more =>
      obtain ⟨_,first,_,_,left,found,right,order⟩ := ih more
      cases order
      exact ⟨_,_ :: first,_,_,.asserted check left,found,right,rfl⟩
    | bumped bump more =>
      obtain ⟨_,_,_,_,left,found,right,order⟩ := ih more
      exact ⟨_,_,_,_,.bumped bump left,found,right,order⟩

def checkPost (p : Program) (globals : Globals) : Post → Option Event
  | .check test => do return .same (← test.compare ⟨globals,[]⟩)
  | .arity expected =>
    if arity p.params = expected then some (.same (Item.num expected).view) else none

inductive Verified (p : Program) (globals : Globals) : Post → Event → Prop where
  | check : Holds ⟨globals,[]⟩ test seen →
      Verified p globals (.check test) (.same seen)
  | length : arity p.params = expected →
      Verified p globals (.arity expected) (.same (Item.num expected).view)

theorem verified {p globals test event}
    (ok : checkPost p globals test = some event) : Verified p globals test event := by
  cases test with
  | check test =>
    rw [checkPost] at ok
    obtain ⟨v,done,ok⟩ := splitBind ok
    cases ok
    exact .check (held done)
  | arity n =>
    rw [checkPost] at ok
    split at ok
    · rename_i same
      cases ok
      exact .length same
    · cases ok

def checkAll (p : Program) (globals : Globals) : List Post → Option (List Event)
  | [] => some []
  | x :: more => do
    let seen ← checkPost p globals x
    return seen :: (← checkAll p globals more)

inductive Checked (p : Program) (globals : Globals) : List Post → List Event → Prop where
  | nil : Checked p globals [] []
  | cons : Verified p globals t seen → Checked p globals tail more →
      Checked p globals (t :: tail) (seen :: more)

theorem verified_all {p globals tests events} (ok : checkAll p globals tests = some events) :
    Checked p globals tests events := by
  induction tests generalizing events with
  | nil => cases ok; exact .nil
  | cons test rest ih =>
    rw [checkAll] at ok
    obtain ⟨seen,done,ok⟩ := splitBind ok
    obtain ⟨tail,more,ok⟩ := splitBind ok
    cases ok
    exact .cons (verified done) (ih more)
end JsProof.Test262.Defaults
