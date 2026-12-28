import Test262ResourceEffectLog

/-! Arguments, receiver and captured cells travel separately across the callback boundary. The same body transition drives direct calls and the initial segment of an async function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open Resources (Invocation)
abbrev Answer := Resources.Answer ResourcePromise.Data

def atom (env : Env) (h : World) (call : Invocation) : Atom → Option V
  | .variableRef x => lookup env h x
  | .self => some call.thisArg
  | .parameter => some (call.args.headD .undef)
  | .literal v => some v

def increment (env : Env) (h : World) (i : ObjectId) (field : String) : Option World := do
  let .primitive (.number n) ← data h i (key field) | none
  let x ← Arrays.asLength n
  guard (x < Arrays.maxLength)
  put env h i field (num (x+1))

theorem counted {env h i field u} (ok : increment env h i field = some u) :
    ∃ n x, Get (ResourceStack.calls env.family) h i (key field) (.object i)
      h.nodes.length (.normal (.primitive (.number n)),h) ∧
      Arrays.asLength n = some x ∧ x < Arrays.maxLength ∧
      Objects.Set (ResourceStack.calls env.family) h i (key field) (num (x+1))
        (.object i) 1 (.normal true,u) := by
  obtain ⟨v,val,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d <;> try cases rest; done
    obtain ⟨x,convert,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,bound,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨_,x,accessed val _,convert,gate.mp bound,ResourceNewTarget.written last⟩
  | _ => cases rest

def pushed (env : Env) (h : World) (a : Invocation) (v : Atom) (second : Option String) :
    Option World := do
  let x ← atom env h a v
  let (value,t) ← match second with
    | none => some (x,h)
    | some name => do makeArray h [x,← lookup env h name]
  Log.push env t "disposed" value

def execute (env : Env) (h : World) (call : Invocation) : Body → Option Answer
  | .result v => some (.ok v,h)
  | .mark none => do
    guard (lookup env h "disposed").isSome
    return (.ok .undef,← put env h env.scope "disposed" (flag true))
  | .mark (some v) => do
    let .object i ← atom env h call v | none
    return (.ok .undef,← put env h i "disposed" (flag true))
  | .increment name => do
    return (.ok .undef,← increment env h env.scope name)
  | .push item second => do
    return (.ok .undef,← pushed env h call item second)
  | .fail none => do
    let (v,t) ← exception env h
    return (.error v,t)
  | .fail (some name) => do return (.error (← lookup env h name),h)

def sync (env : Env) : Resources.Invoke ResourcePromise.Data := fun call h => do
  let f ← callback env h call.fn
  guard (!f.async)
  execute env h call f.body

theorem invoked {env h a ans} :
    sync env a h = some ans ↔
      ∃ body, callback env h a.fn = some ⟨false,body⟩ ∧ execute env h a body = some ans := by
  constructor
  · intro ok
    obtain ⟨⟨async,body⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases async with
    | false => exact ⟨body,got,rest⟩
    | true => cases rest
  · rintro ⟨b,found,result⟩
    rw [sync,found]
    exact result

def touched (env : Env) (h : World) (i : ObjectId) : Access → Option World
  | .none => some h
  | .count => increment env h i "disposeReadCount"
  | .log text => Log.push env h "order" (.primitive (.text text))

def returned (h : World) (owner : ObjectId) (c : Code) : V × World :=
  let (i,t) := makeFunction c.async h
  let store := {t.extra.store with origin := fun j => if j = i then some owner else h.extra.store.origin j}
  (.object i,{t with extra := {t.extra with store := store}})

theorem captured {env : Env} {owner : ObjectId} {g : Getter} {c : Code}
    (entry : searchCode owner env.getters = some g) (produces : g.result = some c) (h : World) :
    ∃ i t, returned h owner c = (.object i,t) ∧ h.node i = none ∧
      callback env t i = some c ∧ t.extra.stacks = h.extra.stacks := by
  obtain ⟨free,callableF,same,_⟩ := ResourceStack.marked c.async h
  refine ⟨_,_,rfl,free,?_,same⟩
  let t := (returned h owner c).2
  let i := (makeFunction c.async h).1
  have marked : callable t i = true := callableF
  have origin : t.extra.store.origin i = some owner := ite_eq_left rfl
  change callback env t i = some c
  rw [callback,marked,origin]
  change (do let a ← searchCode owner env.getters; return ← a.result) = some c
  rw [entry]
  change (do return ← g.result) = some c
  rw [produces]

def access (env : Env) (id : ObjectId) (receiver : V) (args : List V) (h : World) :
    Option (V × World) := do
  guard args.isEmpty
  let .object i := receiver | none
  let g ← searchCode id env.getters
  let t ← touched env h i g.access
  match g.result with
  | some f => return returned t id f
  | none => return (.undef,t)

def calls (env : Env) : Calls (Resources.Slots ResourcePromise.Data) :=
  fun id receiver args h => match access env id receiver args h with
    | some (v,t) => (.normal v,t)
    | none => (.typeError,h)

def hooks (env : Env) : Resources.Lookup ResourcePromise.Data :=
  ⟨marker,calls env,callable⟩

end JsProof.Test262.ResourceEffect
