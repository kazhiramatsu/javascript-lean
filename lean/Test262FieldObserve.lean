import Test262FieldProbe

/-!
Observe ordinary property lookup, own-property tests, method calls and
synchronous generator results. The right side of a SameValue assertion
runs in the heap left by its left side.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def Reference.present (r : Reference) (env : Env) (h : Store) : Option Bool := do
  let id ← r.target.id h
  let key ← r.label.resolve env
  let o ← h.node id
  return (o.own key).isSome

theorem is_some {α : Type} (value : Option α) :
    value.isSome = true ↔ ∃ x, value = some x := by
  cases value with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h
  | some v => exact ⟨fun _ => ⟨v,rfl⟩,fun _ => rfl⟩

theorem Reference.presence {r : Reference} {env h flag}
    (ok : r.present env h = some flag) :
    ∃ id key o, r.target.id h = some id ∧ r.label.resolve env = some key ∧
      h.node id = some o ∧ (flag = true ↔ ∃ d, o.own key = some d) := by
  rw [present] at ok
  obtain ⟨id,found,ok⟩ := splitBind ok
  obtain ⟨key,label,ok⟩ := splitBind ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  cases ok
  exact ⟨id,key,o,found,label,node,is_some _⟩

theorem target_stable (target : Target) {a b : Store} (same : b.extra = a.extra) :
    target.id b = target.id a := by
  rw [WithProperties.Target.id,WithProperties.Target.id,bound,bound,same]

theorem Probe.Verified.absent {p : Probe} {env h old after}
    (ok : p.Verified env h old after) :
    p.site.present env after = some false ∧ p.run env after = none := by
  obtain ⟨id,key,o,found,label,node,missing,same⟩ := ok.deleted
  have hit := (target_stable p.site.target same).trans found
  constructor
  · rw [Reference.present,hit]
    change (do
      let key ← p.site.label.resolve env
      let o ← after.node id
      return (o.own key).isSome) = some false
    rw [label]
    change (do let o ← after.node id
               return (o.own key).isSome) = some false
    rw [node]
    change some (o.own key).isSome = some false
    rw [missing]
    rfl
  · cases result : p.run env after with
    | none => rfl
    | some pair =>
      obtain ⟨value,last⟩ := pair
      obtain ⟨id',key',_,found',label',_,_,_,_,check⟩ := Probe.verified result
      cases Option.some.inj (hit.symm.trans found')
      cases Option.some.inj (label.symm.trans label')
      obtain ⟨stored,_,_,_,node',own,_⟩ := check (fun _ _ _ state => (.typeError,state))
      cases Option.some.inj (node.symm.trans node')
      rw [missing] at own
      cases own

def Reference.read (r : Reference) (env : Env) (h : Store) : Option Objects.Value := do
  let id ← r.target.id h
  let key ← r.label.resolve env
  let result ← search h id key h.nodes.length
  match result with
  | none => some .undef
  | some ⟨_,.data v ..⟩ => some v
  | _ => none

def Reference.Reads (r : Reference) (env : Env) (h : Store) (v : Objects.Value) : Prop :=
  ∃ id key, r.target.id h = some id ∧ r.label.resolve env = some key ∧
    ∀ call, Get call h id key (.object id) h.nodes.length (.normal v,h)

theorem Reference.reads {r : Reference} {env h v} (ok : r.read env h = some v) :
    r.Reads env h v := by
  rw [read] at ok
  obtain ⟨id,found,ok⟩ := splitBind ok
  obtain ⟨key,label,ok⟩ := splitBind ok
  obtain ⟨result,seen,ok⟩ := splitBind ok
  cases result with
  | none =>
    cases ok
    exact ⟨id,key,found,label,fun _ => ⟨_,search_iff.mpr seen,.absent⟩⟩
  | some prop =>
    obtain ⟨owner,d⟩ := prop
    cases d with
    | accessor => cases ok
    | data =>
      cases ok
      exact ⟨id,key,found,label,fun _ => ⟨_,search_iff.mpr seen,.data⟩⟩

def Expr.eval (env : Env) (h : Store) : Expr → Option (Objects.Value × Store)
  | .scalar x => do return (← x.eval env,h)
  | .read r => do return (← r.read env h,h)
  | .call i false => do
    let (.normal v,next) ← Classes.invoke (applyCode 1) h i | none
    return (.primitive v,next)
  | .call i true => do
    let (.normal r,next) ← Generators.resume (applyCode 1) h (.direct i) | none
    return (.primitive r.value,next)

inductive Evaluates (env : Env) (h : Store) : Expr → Objects.Value → Store → Prop
  | scalar : x.eval env = some v → Evaluates env h (.scalar x) v h
  | read : r.Reads env h v → Evaluates env h (.read r) v h
  | call : Classes.invoke (applyCode 1) h i = some (.normal v,next) →
      Evaluates env h (.call i false) (.primitive v) next
  | resume : Generators.resume (applyCode 1) h (.direct i) = some (.normal r,next) →
      Evaluates env h (.call i true) (.primitive r.value) next

theorem evaluated {env h e v next} (ok : Expr.eval env h e = some (v,next)) :
    Evaluates env h e v next := by
  cases e with
  | scalar =>
    rw [Expr.eval] at ok
    obtain ⟨_,found,ok⟩ := splitBind ok
    cases ok
    exact .scalar found
  | read =>
    rw [Expr.eval] at ok
    obtain ⟨_,found,ok⟩ := splitBind ok
    cases ok
    exact .read (Reference.reads found)
  | call i next =>
    cases next with
    | false =>
      rw [Expr.eval] at ok
      obtain ⟨⟨out,_⟩,called,ok⟩ := splitBind ok
      cases out with
      | typeError | throwValue => cases ok
      | normal => cases ok; exact .call called
    | true =>
      rw [Expr.eval] at ok
      obtain ⟨⟨out,_⟩,called,ok⟩ := splitBind ok
      cases out with
      | typeError | throwValue => cases ok
      | normal => cases ok; exact .resume called

inductive Event where
  | same (value : Objects.Value)
  | own (present : Bool)
  | property (old : Objects.Value) (enumerable : Bool)
  deriving Repr, DecidableEq

def step (env : Env) (h : Store) : Check → Option (Event × Store)
  | .same left right => do
    let (x,next) ← left.eval env h
    let (y,after) ← right.eval env next
    if Properties.same x y then some (.same x,after) else none
  | .own r expected => do
    let hit ← r.present env h
    if hit = expected then some (.own hit,h) else none
  | .property p => do
    let (old,next) ← p.run env h
    return (.property old p.enumerable,next)

inductive Passed (env : Env) (h : Store) : Check → Event → Store → Prop
  | same : Evaluates env h left value next → Evaluates env next right value after →
      Passed env h (.same left right) (.same value) after
  | own : r.present env h = some expected → Passed env h (.own r expected) (.own expected) h
  | property : p.Verified env h old after →
      Passed env h (.property p) (.property old p.enumerable) after

theorem passed {env h c evt after} (ok : step env h c = some (evt,after)) :
    Passed env h c evt after := by
  cases c with
  | same left right =>
    rw [step] at ok
    obtain ⟨⟨x,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨y,last⟩,second,ok⟩ := splitBind ok
    change (if Properties.same x y then some (Event.same x,last) else none) = _ at ok
    split at ok
    · rename_i same
      cases (Properties.same_iff x y).mp same
      cases ok
      exact .same (evaluated first) (evaluated second)
    · cases ok
  | own r expected =>
    rw [step] at ok
    obtain ⟨v,found,ok⟩ := splitBind ok
    change (if v = expected then some (Event.own v,h) else none) = _ at ok
    split at ok
    · rename_i same; cases same; cases ok; exact .own found
    · cases ok
  | property p =>
    rw [step] at ok
    obtain ⟨⟨old,next⟩,run,ok⟩ := splitBind ok
    cases ok
    exact .property (Probe.verified run)
end JsProof.Test262.Classes.Fields
