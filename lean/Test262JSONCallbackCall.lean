import Test262JSONStringMethods
import ObjectDelete

/-! Small closures for JSON processing. Captured bindings are read at
call time, including a binding that was initialized after its accessor
was created. A conditional replacer sees the key and the value handed
to it after any toJSON call. A missing computation is unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCallback
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONStringValue (Term)
open JSONMethodState (State Info asPlain record raise literal)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Body where
  | give (expr : Term)
  | choose (label : Text) (test : Option JSONDirect.Literal) (expr : Term)
  | erase (field : Text) (expr : Term)
  | fail
  deriving Repr, Lean.ToExpr

abbrev Table := List (ObjectId × Body)

def lookup (slots : Table) (id : ObjectId) : Option Body :=
  (slots.find? (fun pair => decide (pair.1 = id))).map Prod.snd

def give (s : State) (expr : Term) : Option (Outcome Info V) := do
  let (v,t) ← literal s expr
  return (.normal v,t)

def admitted (v : V) : Option JSONDirect.Literal → Bool
  | none => true
  | some test => test.eval.any (fun d => decide (v = .primitive d))

def pair : List V → Option (Text × V)
  | [.primitive (.text k),v] => some (k,v)
  | _ => none

theorem pair_eq {args key v} (ok : pair args = some (key,v)) :
    args = [.primitive (.text key),v] := by
  cases args with
  | nil => cases ok
  | cons x tail =>
    cases tail with
    | nil =>
      cases x <;> try cases ok
      rename_i d
      cases d <;> cases ok
    | cons y rest =>
      cases x with
      | object | symbol => cases ok
      | primitive d =>
        cases d <;> try cases ok
        cases rest <;> cases ok
        rfl

def enter (s : State) (receiver : V) (args : List V) : Body → Option (Outcome Info V)
  | .give expr => give s expr
  | .fail => some (raise s)
  | .choose name test expr => do
    let (key,v) ← pair args
    if key = name then
      guard (admitted v test)
      give s expr
    else return (.normal v,s)
  | .erase field expr => do
    let .object i := receiver | none
    let (.normal true,t) ← Deletion.remove s i (.string field) | none
    give t expr

def invoke (slots : Table) (s : State) (fn : ObjectId) (receiver : V) (args : List V) :
    Option (Outcome Info V) := do
  let body ← lookup slots fn
  enter (record s fn receiver args) receiver args body

inductive Returned (s : State) (receiver : V) (args : List V) : Body → Outcome Info V → Prop where
  | give : literal s expr = some (v,t) → Returned s receiver args (.give expr) (.normal v,t)
  | fail : Returned s receiver args .fail (raise s)
  | keep : args = [.primitive (.text key),v] → key ≠ name →
      Returned s receiver args (.choose name test expr) (.normal v,s)
  | replace : args = [.primitive (.text name),v] → admitted v test = true →
      literal s expr = some (w,t) →
      Returned s receiver args (.choose name test expr) (.normal w,t)
  | erase : receiver = .object i →
      Deletion.Removed s i (.string field) (.normal true,t) →
      literal t expr = some (v,u) → Returned s receiver args (.erase field expr) (.normal v,u)

theorem given {s expr out} (ok : give s expr = some out) :
    ∃ v t, literal s expr = some (v,t) ∧ out = (.normal v,t) := by
  unfold give at ok
  obtain ⟨⟨v,t⟩,eval,ok⟩ := bind_some_iff.mp ok
  exact ⟨v,t,eval,(Option.some.inj ok).symm⟩

theorem returned {s receiver args body out} (ok : enter s receiver args body = some out) :
    Returned s receiver args body out := by
  cases body with
  | give expr =>
    obtain ⟨v,t,eval,rfl⟩ := given ok
    exact .give eval
  | fail => cases ok; exact .fail
  | choose name test expr =>
    rw [enter] at ok
    obtain ⟨⟨key,v⟩,matched,ok⟩ := bind_some_iff.mp ok
    dsimp only at ok
    have eq := pair_eq matched
    · by_cases matchesName : key = name
      · rw [ite_eq_left matchesName] at ok
        obtain ⟨_,checked,ok⟩ := bind_some_iff.mp ok
        obtain ⟨w,t,eval,rfl⟩ := given ok
        subst key
        exact .replace eq (acceptedGuard checked) eval
      · rw [ite_eq_right matchesName] at ok
        cases ok
        exact .keep eq matchesName
  | erase field expr =>
    cases receiver with
    | primitive | symbol => cases ok
    | object i =>
      rw [enter] at ok
      obtain ⟨⟨result,t⟩,deleted,ok⟩ := bind_some_iff.mp ok
      cases result with
      | normal b =>
        cases b with
        | false => cases ok
        | true =>
          obtain ⟨v,u,eval,rfl⟩ := given ok
          exact .erase rfl (Deletion.remove_iff.mp deleted) eval
      | _ => cases ok

def Invoked (slots : Table) (s : State) (fn : ObjectId) (receiver : V) (args : List V)
    (out : Outcome Info V) :=
  ∃ body, lookup slots fn = some body ∧ Returned (record s fn receiver args) receiver args body out

theorem invoked {slots s fn receiver args out}
    (ok : invoke slots s fn receiver args = some out) : Invoked slots s fn receiver args out := by
  unfold invoke at ok
  obtain ⟨body,found,entered⟩ := bind_some_iff.mp ok
  exact ⟨body,found,returned entered⟩

end JsProof.Test262.JSONCallback
