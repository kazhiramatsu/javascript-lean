import Test262DecoratorGroupsResolve

/-!
ApplyDecoratorsToClassDefinition and ApplyDecoratorsToElementDefinition
restricted to terminating empty callbacks. Each call carries the target
value and a context projection. The body never reads the context or
registers an initializer, so its unobservable allocation is omitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

inductive Target where
  | constructor (k : Class)
  | method (isStatic : Bool) (id : ObjectId)
  | field (isStatic : Bool)
  deriving Repr, DecidableEq

def Target.argument : Target → Objects.Value
  | .constructor k => .object k.ctor
  | .method _ id => .object id
  | .field _ => .primitive .undef

inductive Context where
  | className (nested : Bool)
  | methodName (isStatic : Bool)
  | fieldName (isStatic : Bool)
  deriving Repr, DecidableEq

def Target.context : Target → Context
  | .constructor k => .className k.inner
  | .method s _ => .methodName s
  | .field s => .fieldName s

structure Call where
  decorator : Saved
  value : Objects.Value
  context : Context
  deriving Repr

def invoke (target : Target) (dec : Saved) : Call :=
  ⟨dec,target.argument,target.context⟩

/-- Only empty function and arrow bodies are callable decorators here.
    The factory form must already have evaluated its call in resolve. -/
def returnsUndefined (w : World) (d : Saved) : Bool :=
  match w.code d.entry.callback with
  | some .arrow | some .empty => true
  | _ => false

def dispatch (w : World) (target : Target) :
    List Saved → Option (Target × List Call)
  | [] => some (target,[])
  | d::ds => do
    guard (returnsUndefined w d)
    let (last,fired) ← dispatch w target ds
    some (last,invoke target d::fired)

inductive Called (w : World) (t : Target) : List Saved → List Call → Prop where
  | done : Called w t [] []
  | next : returnsUndefined w d = true → Called w t ds calls →
      Called w t (d::ds) (invoke t d::calls)

theorem Called.run (ok : Called w t ds calls) :
    dispatch w t ds = some (t,calls) := by
  induction ok with
  | done => rfl
  | @next d ds log h _ ih =>
    rw [dispatch,h]
    change (do
      let (last,fired) ← dispatch w t ds
      some (last,invoke t d::fired)) = _
    rw [ih]
    rfl

theorem dispatch_iff {w : World} {t u ds calls} :
    dispatch w t ds = some (u,calls) ↔ u = t ∧ Called w t ds calls := by
  refine ⟨?_,?_⟩
  · induction ds generalizing u calls with
    | nil => intro h; cases h; exact ⟨rfl,.done⟩
    | cons d ds ih =>
      intro ok
      rw [dispatch] at ok
      cases h : returnsUndefined w d with
      | false => rw [h] at ok; cases ok
      | true =>
        rw [h] at ok
        change (do
          let (last,fired) ← dispatch w t ds
          some (last,invoke t d::fired)) = _ at ok
        cases e : dispatch w t ds with
        | none => rw [e] at ok; cases ok
        | some pair =>
          obtain ⟨last,log⟩ := pair
          rw [e] at ok
          cases ok
          obtain ⟨eq,legal⟩ := ih e
          exact ⟨eq,.next h legal⟩
  · rintro ⟨rfl,k⟩
    exact k.run

theorem Called.trace (ok : Called w t ds calls) :
    calls = ds.map (invoke t) := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg (List.cons _) ih

def applyList (w : World) (t : Target) (ds : List Saved) := dispatch w t ds.reverse

def expressionOf (c : Call) := c.decorator.expr

/-- The callback order is the exact opposite of the expression order.
    Both identity of the given target and all reference records survive. -/
theorem order {w u v : World} {es ds t x calls}
    (evaluated : evaluate w es = some (ds,u))
    (applied : applyList v t ds = some (x,calls)) :
    x = t ∧ calls = ds.reverse.map (invoke t) ∧ calls.map expressionOf = es.reverse := by
  obtain ⟨eq,valid⟩ := dispatch_iff.mp applied
  refine ⟨eq,valid.trace,?_⟩
  rw [valid.trace,List.map_map]
  change ds.reverse.map Saved.expr = _
  rw [List.map_reverse,(evaluate_iff.mp evaluated).order]

theorem no_new_initializer {w : World} {d ds t call calls}
    (step : Called w t (d::ds) (call::calls)) :
    (w.code d.entry.callback = some .arrow ∨ w.code d.entry.callback = some .empty) ∧
    call.value = t.argument ∧ call.context = t.context ∧ call.decorator.entry = d.entry := by
  cases step with
  | next h =>
    refine ⟨?_,rfl,rfl,rfl⟩
    unfold returnsUndefined at h
    cases k : w.code d.entry.callback with
    | none => rw [k] at h; cases h
    | some c =>
      cases c with
      | factory => rw [k] at h; cases h
      | empty => exact .inr rfl
      | arrow => exact .inl rfl

end JsProof.Test262.DecoratorGroups
