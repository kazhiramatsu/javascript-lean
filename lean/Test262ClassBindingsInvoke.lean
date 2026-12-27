import Test262ClassBindingsProperties

/-!
A prototype call selects the saved function rather than re-resolving
its body as outer code. An assert.throws must first obtain the callable.
Only an attempted write to the initialized strict class binding witnesses
the TypeError in this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def Path.resolve (s : State) : Path → Option Closure
  | .binding x => do
    let .closure f ← s.outside x | none
    return f
  | .member x k => do
    let .constructor ← s.outside x | none
    Defaults.lookup k s.methods

inductive Selected (s : State) : Path → Closure → Prop where
  | lexical : s.outside x = some (.closure f) → Selected s (.binding x) f
  | prototype : s.outside x = some .constructor →
      DataRead 0 0 "prototype" (.object 1) false false false →
      Defaults.lookup k s.methods = some f →
      DataRead 1 1 k (.object 3) true false true →
      Selected s (.member x k) f

theorem selected {s path f} (ok : Path.resolve s path = some f) : Selected s path f := by
  cases path with
  | binding x =>
    rw [Path.resolve] at ok
    obtain ⟨v,hit,ok⟩ := Defaults.splitBind ok
    cases v <;> cases ok
    exact .lexical hit
  | member x k =>
    rw [Path.resolve] at ok
    obtain ⟨v,hit,ok⟩ := Defaults.splitBind ok
    cases v <;> try cases ok
    exact .prototype hit (data_read ..) ok (data_read ..)

def Path.invoke (s : State) (path : Path) : Option Effect := do
  let f ← path.resolve s
  f.invoke s

theorem typeError_origin {f : Closure} {s t} (ok : f.invoke s = some (.typeError,t)) :
    ∃ x v, f = ⟨.inside,.write x v⟩ ∧ s.inner = some x ∧ s.ready = true ∧ t = s := by
  obtain ⟨region,probe⟩ := f
  cases probe with
  | read x =>
    change (s.get region x >>= fun a => some (a,s)) = _ at ok
    obtain ⟨answer,got,done⟩ := Defaults.splitBind ok
    cases done
    rw [State.get] at got
    split at got
    · cases flag : s.ready <;> rw [flag] at got <;> cases got
    · obtain ⟨_,_,bad⟩ := Defaults.splitBind got; cases bad
  | write x v =>
    change s.set region x (.scalar v) = _ at ok
    rw [State.set] at ok
    split at ok
    · rename_i captured
      cases flag : s.ready with
      | false => rw [flag] at ok; cases ok
      | true =>
        rw [flag] at ok; cases ok
        cases region with
        | outside => cases captured
        | inside =>
          cases boundName : s.inner with
          | none => unfold State.captured at captured; rw [boundName] at captured; cases captured
          | some y =>
            unfold State.captured at captured
            rw [boundName] at captured
            have same : x = y := of_decide_eq_true captured
            cases same
            exact ⟨x,v,rfl,rfl,rfl,rfl⟩
    · obtain ⟨_,_,bad⟩ := Defaults.splitBind ok; cases bad

theorem invoked_error {s path t} (ok : Path.invoke s path = some (.typeError,t)) :
    ∃ x v, Selected s path ⟨.inside,.write x v⟩ ∧ s.inner = some x ∧
      s.ready = true ∧ t = s := by
  rw [Path.invoke] at ok
  obtain ⟨f,got,ok⟩ := Defaults.splitBind ok
  obtain ⟨x,v,rfl,hit,ready,same⟩ := typeError_origin ok
  exact ⟨_,_,selected got,hit,ready,same⟩

def Term.eval (s : State) : Term → Option V
  | .scalar v => some (.scalar v)
  | .read x => s.outside x
  | .invoke target => do
    let f ← target.resolve s
    let .read x := f.action | none
    let .value v ← s.get f.scope x | none
    return v

theorem term_read {s path v} (ok : Term.eval s (.invoke path) = some v) :
    ∃ f, Selected s path f ∧ f.invoke s = some (.value v,s) := by
  rw [Term.eval] at ok
  obtain ⟨⟨region,p⟩,found,ok⟩ := Defaults.splitBind ok
  cases p with
  | write => cases ok
  | read x =>
    obtain ⟨answer,got,ok⟩ := Defaults.splitBind ok
    cases answer <;> cases ok
    refine ⟨_,selected found,?_⟩
    change (s.get region x >>= fun a => some (a,s)) = _
    change s.get region x = _ at got
    rw [got]; rfl

def V.typeName : V → String
  | .scalar .undef => "undefined"
  | .scalar .null | .errorObject => "object"
  | .scalar (.flag _) => "boolean"
  | .scalar (.number _) => "number"
  | .scalar (.text _) => "string"
  | .scalar (.big _) => "bigint"
  | .constructor | .parent .. | .closure _ => "function"

def Query.eval (s : State) (q : Query) : Option V := do
  let value ← q.term.eval s
  if q.typeOf then return .scalar (.text (units value.typeName))
  return value
end JsProof.Test262.ClassBindings
