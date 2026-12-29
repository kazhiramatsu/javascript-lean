import Test262JSONBigIntOps

/-! Sequence prototype writes, local bindings, serialization calls
and counter assertions. Both script modes run independently. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigInt
open Objects
open Values (Text Number)
open GeneratorMeta (V)
open BigIntMethod (Origin)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Amount where
  | bigint (z : Int)
  | cast (n : Nat)
  deriving Repr, Lean.ToExpr

def amount : Amount → Option Int
  | .bigint z => some z
  | .cast n => do
    let .value z ← BigIntConversion.invoke (.primitive (.number (Number.ofNat n))) | none
    return z

theorem converted {n z} (ok : amount (.cast n) = some z) :
    BigIntConversion.Called (.primitive (.number (Number.ofNat n))) (.value z) := by
  rw [amount] at ok
  obtain ⟨r,got,last⟩ := bind_some_iff.mp ok
  cases r <;> cases last
  exact BigIntConversion.called_iff.mp got

inductive Expr where
  | plain (value : Amount)
  | wrapped (origin : Origin) (value : Amount)
  | ref (name : String)
  deriving Repr, Lean.ToExpr

def localValue (s : State) (name : String) :=
  (s.extra.locals.find? fun p => p.1 == name).map Prod.snd

def evaluate (s : State) : Expr → Option (V × State)
  | .plain value => do return (.primitive (.big (← amount value)),s)
  | .wrapped origin value => do
    let (i,t) := box origin s (← amount value)
    return (.object i,t)
  | .ref name => do return (← localValue s name,s)

theorem evaluated_box {s origin value v t}
    (ok : evaluate s (.wrapped origin value) = some (v,t)) :
    ∃ z i, amount value = some z ∧ v = .object i ∧
      Boxing.Executes (realm origin) s .call (.primitive (.big z))
        ⟨.normal i,t,[.box (.primitive (.big z)) (.normal i)]⟩ ∧
      slot t i = some ⟨i,origin,z⟩ := by
  rw [evaluate] at ok
  obtain ⟨z,cast,last⟩ := bind_some_iff.mp ok
  cases last
  exact ⟨z,_,cast,rfl,(boxed s origin z).1,(boxed s origin z).2.2.1⟩

inductive Goal where
  | same (value : Text)
  | typeError
  deriving Repr, Lean.ToExpr

inductive Statement where
  | define (origin : Origin) (body : Hook)
  | decl (name : String) (expr : Expr)
  | reset (n : Nat)
  | count (n : Nat)
  | test (value : Expr) (replacer : Option Replacer) (want : Goal)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def bind (s : State) (name : String) (v : V) : State :=
  {s with extra := {s.extra with locals := (name,v)::s.extra.locals}}

def reset (s : State) (n : Nat) : State :=
  {s with extra := {s.extra with counter := some n}}

def step (strict : Bool) (s : State) : Statement → Option State
  | .define origin body => install s origin body
  | .decl name expr => do
    let (v,t) ← evaluate s expr
    return bind t name v
  | .reset n => some (reset s n)
  | .count n => do
    guard (decide (s.extra.counter = some n))
    return s
  | .test expr r want => do
    let (v,t) ← evaluate s expr
    let (answer,u) ← runRoot strict t v r
    match answer,want with
    | .normal (some value),.same expected =>
      guard (decide (value = expected))
      return u
    | .typeError,.typeError => return u
    | _,_ => none

inductive Step (strict : Bool) (s : State) : Statement → State → Prop where
  | define : Installed s origin body t → Step strict s (.define origin body) t
  | decl : evaluate s expr = some (v,t) → Step strict s (.decl name expr) (bind t name v)
  | reset : Step strict s (.reset n) (JSONBigInt.reset s n)
  | count : s.extra.counter = some n → Step strict s (.count n) s
  | same : evaluate s expr = some (v,t) → Serialized strict t v r (.normal (some result),u) →
      Step strict s (.test expr r (.same result)) u
  | typeError : evaluate s expr = some (v,t) → Serialized strict t v r (.typeError,u) →
      Step strict s (.test expr r .typeError) u

theorem stepped {strict s x t} (ok : step strict s x = some t) : Step strict s x t := by
  cases x with
  | define => exact .define (installed ok)
  | decl =>
    rw [step] at ok
    obtain ⟨⟨v,u⟩,value,last⟩ := bind_some_iff.mp ok
    cases last
    exact .decl value
  | reset => cases ok; exact .reset
  | count =>
    rw [step] at ok
    obtain ⟨_,count,last⟩ := bind_some_iff.mp ok
    cases last
    exact .count (of_decide_eq_true (acceptedGuard count))
  | test expr r goal =>
    rw [step] at ok
    obtain ⟨⟨v,u⟩,value,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨answer,h⟩,ran,ok⟩ := bind_some_iff.mp ok
    cases answer with
    | throwValue => cases goal <;> cases ok
    | typeError => cases goal <;> cases ok; exact .typeError value (serialized ran)
    | normal item =>
      cases item with
      | none => cases goal <;> cases ok
      | some text =>
        cases goal with
        | typeError => cases ok
        | same expected =>
          obtain ⟨_,eq,last⟩ := bind_some_iff.mp ok
          have matchText := of_decide_eq_true (acceptedGuard eq)
          cases last
          cases matchText
          exact .same value (serialized ran)

def run (strict : Bool) (s : State) : Program → Option State
  | [] => some s
  | x::xs => do run strict (← step strict s x) xs

inductive Sequence (strict : Bool) : State → Program → State → Prop where
  | nil : Sequence strict s [] s
  | cons : Step strict s x t → Sequence strict t xs u → Sequence strict s (x::xs) u

theorem executed {strict s p t} (ok : run strict s p = some t) : Sequence strict s p t := by
  induction p generalizing s with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (run false initial p).isSome && (run true initial p).isSome
def Verified (p : Program) := ∀ strict, ∃ t, Sequence strict initial p t

theorem verified {p} (ok : check p = true) : Verified p := by
  intro strict
  have good : (run strict initial p).isSome = true := by
    cases strict
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  cases r : run strict initial p with
  | none => rw [r] at good; cases good
  | some t => exact ⟨t,executed r⟩

end JsProof.Test262.JSONBigInt
