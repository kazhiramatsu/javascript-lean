import Test262DateUnboundGlobal
import ObjectDateHint

/-!
The global var is created before the forEach and assigned afterwards.
The callback uses the explicit Script this. The final identifier call
uses the global environment record's WithBaseObject, which is undefined.
The built-ins do not perform sloppy this substitution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateUnbound
open Objects Objects.Dates
open GeneratorMeta (V key)
open TopLevel (Env Goal)

structure Program where
  keys : List Key
  localKey : Key
  method : DateJSONRealm.Method
  hint : Option Values.Text
  typeError : Bool
  deriving Lean.ToExpr

def has (h : H) (i : ObjectId) (k : Key) (v : V) : Bool :=
  match (h.node i).bind (fun o => o.own k) with
  | some (.data y _ _ _) => decide (y = v)
  | _ => false

theorem read {h i k v} (ok : has h i k v = true) : IntrinsicOwn.Reads h i k v := by
  unfold has at ok
  cases hit : (h.node i).bind (fun o => o.own k) with
  | none => rw [hit] at ok; cases ok
  | some d =>
    obtain ⟨_,node,own⟩ := Assign.bind_some_iff.mp hit
    rw [hit] at ok
    cases d with
    | accessor => cases ok
    | data y =>
      have eq : y = v := of_decide_eq_true ok
      cases eq
      exact IntrinsicOwn.reads node own

def captured (m : DateJSONRealm.Method) (h : H) : Bool :=
  has h 0 (key "prototype") (.object 1) &&
    has h 10 (key "toPrimitive") (.symbol DateHintRealm.symbol) &&
    has h 1 m.key (.object m.id)

theorem extracted {m h} (ok : captured m h = true) : m.reads h := by
  rw [captured,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨read ok.1.1,fun _ => read ok.1.2,read ok.2,by cases m <;> rfl⟩

def delivered (e : Env) (goal : Goal) (k : Key) : Option (V × V) := do
  let v ← e.read goal k
  return (v,.undef)

def setup (p : Program) (strict : Bool) : Option H := do
  let goal := Goal.script strict
  let initial ← fresh.declare goal p.localKey .variable
  let h ← loop initial p.keys
  guard (captured p.method h)
  let o ← h.node global
  let env ← (Env.mk o []).assign goal p.localKey (.object p.method.id)
  guard (decide (delivered env goal p.localKey = some (.object p.method.id,.undef)))
  return h.setNode global env.target

def Prepared (p : Program) (strict : Bool) (t : H) : Prop :=
  let goal := Goal.script strict
  ∃ initial h o env, fresh.declare goal p.localKey .variable = some initial ∧
    goal.thisValue global = .object global ∧
    ArrayCallback.Executes ops (start initial p.keys) request ⟨.normal .undef,h,events 0 p.keys⟩ ∧
    p.method.reads h ∧ h.node global = some o ∧
    (Env.mk o []).assign goal p.localKey (.object p.method.id) = some env ∧
    delivered env goal p.localKey = some (.object p.method.id,.undef) ∧
    t = h.setNode global env.target

theorem prepared {p strict t} (ok : setup p strict = some t) : Prepared p strict t := by
  unfold setup at ok
  obtain ⟨_,declared,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨loaded,rest⟩ := DescriptorScripts.guard_then.mp rest
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,bound,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp rest
  exact ⟨_,_,_,_,declared,rfl,looped ran,extracted loaded,hit,bound,
    of_decide_eq_true same,(Option.some.inj eq).symm⟩

def rejected (p : Program) (h : H) : Prop :=
  match p.method with
  | .hint => ∀ conv, ToPrimitive.run conv h .undef
      ((p.hint.map fun s => Objects.Value.primitive (.text s)).getD .undef) = some (.typeError,h)
  | .json => ∀ json, ToJSON.run json h .undef = some (.typeError,h)

theorem early (p : Program) (h : H) : rejected p h := by
  unfold rejected
  cases p.method with
  | hint => exact ToPrimitive.early h (v := .undef) trivial _
  | json => exact ToJSON.early h (.inl rfl)

def check (p : Program) : Bool :=
  match setup p false with
  | none => false
  | some h => p.typeError && DateHintRealm.constructorPresent h

def Verified (p : Program) : Prop :=
  p.typeError = true ∧ ∀ strict, ∃ h t, Prepared p strict h ∧ rejected p h ∧
    DateRealm.Caught DateHintRealm.realm ⟨h,fun _ => none⟩ t

theorem assign_mode (o : Object) (k : Key) (v : V) (strict : Bool) :
    (Env.mk o []).assign (.script strict) k v =
    (Env.mk o []).assign (.script false) k v := by
  simp only [Env.assign,TopLevel.find]
  cases o.own k with
  | none => rfl
  | some d => cases d with
    | accessor => rfl
    | data _ a b c => cases a <;> cases b <;> cases c <;> rfl

theorem read_mode (e : Env) (k : Key) (strict : Bool) :
    delivered e (.script strict) k = delivered e (.script false) k := by
  unfold delivered Env.read
  cases TopLevel.find k e.locals with
  | some => rfl
  | none =>
    cases e.target.own k with
    | none => rfl
    | some d => cases d with
      | accessor => rfl
      | data _ a b c => cases a <;> cases b <;> cases c <;> rfl

theorem Prepared.modes {p t} (a : Prepared p false t) (strict : Bool) :
    Prepared p strict t := by
  obtain ⟨d,h,o,e,declare,_,exec,reads,node,assigned,ok,out⟩ := a
  exact ⟨d,h,o,e,declare,rfl,exec,reads,node,(assign_mode _ _ _ _).trans assigned,
    (read_mode _ _ _).trans ok,out⟩

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : setup p false with
  | none => rw [ran] at ok; cases ok
  | some h =>
    rw [ran] at ok
    obtain ⟨accept,hit⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨_,caught⟩ := DateHintRealm.thrown hit
    exact ⟨accept,fun strict => ⟨h,_,(prepared ran).modes strict,early p h,caught⟩⟩

end JsProof.Test262.DateUnbound
