import Test262ResourceEffectPair
import ObjectPrototypeWalk

/-! Verify the stack method and connect each completed disposal to a synchronous traversal or an asynchronous job trace. Inspect the nested errors by identity, including both prototypes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open Resources (Pending)

abbrev AnswerAt := Pending V × World

def close (f : Frame) (x : String) : Option AnswerAt := do
  match f.env.family with
  | .sync =>
    let i ← resolve f x "dispose"
    let (.ok c,h) ← Resources.dispose 39 (sync f.env) (.object i) f.heap | none
    return (c,h)
  | .async => Jobs.close f x

inductive Closed (f : Frame) (x : String) : AnswerAt → Prop where
  | ordinary : f.env.family = .sync → resolve f x "dispose" = some i →
      Resources.beginDispose .sync (.object i) f.heap = (.normal entries,h) →
      Resources.Drained 39 (sync f.env) entries (.ok .undef) h out → Closed f x out
  | asynchronous : f.env.family = .async → Jobs.Started f.env (Jobs.seed f.heap) x ticket m →
      ResourceQueue.subscribe m.queue ticket.out .observe = some q →
      Jobs.Trace f.env {m with queue := q} s → s.finished = some r →
      Jobs.unpack r = some result → Closed f x (result,s.world)

theorem closed {f x out} (ok : close f x = some out) : Closed f x out := by
  cases k : f.env.family with
  | async =>
    rw [close,k] at ok
    obtain ⟨c,h⟩ := out
    obtain ⟨ticket,m,q,s,r,start,sub,drain,done,ans,rfl⟩ := Jobs.closed ok
    exact .asynchronous k start sub drain done ans
  | sync =>
    rw [close,k] at ok
    obtain ⟨i,method,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,world⟩,exec,last⟩ := Assign.bind_some_iff.mp tail
    cases answer with
    | error => cases last
    | ok v =>
      cases last
      cases take : Resources.beginDispose .sync (.object i) f.heap with
      | mk c h =>
        rw [Resources.dispose,take] at exec
        cases c <;> try cases exec; done
        obtain ⟨⟨result,u⟩,run,last⟩ := Assign.bind_some_iff.mp exec
        cases last
        exact .ordinary k method take (Resources.drain_iff.mp run)

def expect (f : Frame) : Option World := do
  if f.env.family = .async then Jobs.rejection f
  else
    let ctor ← f.env.errorClass
    let (.error (.object e),h) ← close f "stack" | none
    guard (load .sync h e "constructor" = some (.object ctor))
    return h

def wrapper (k : Family) (h : World) (i : ObjectId) : Option Unit := do
  guard (load k h 2 "SuppressedError" = some (.object 38))
  guard (load k h 38 "prototype" = some (.object 39))
  guard (h.extra.errorData i)
  let o ← h.node i
  match k with
  | .sync =>
    guard (callable h 38)
    guard (Prototypes.walk h 39 o.prototype h.nodes.length = some true)
  | .async =>
    guard (load k h 2 "Object" = some (.object 15))
    guard (load k h 15 "getPrototypeOf" = some (.object 17))
    guard (o.prototype = some 39)

theorem ancestry {k h i} (ok : wrapper k h i = some ()) :
    h.extra.errorData i = true ∧ ∃ o, h.node i = some o ∧
      Prototypes.leads h o.prototype 39 ∧ (k = .async → o.prototype = some 39) := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,marked,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp rest
  refine ⟨gate.mp marked,o,node,?_⟩
  cases k with
  | sync =>
    obtain ⟨_,_,walk⟩ := Assign.bind_some_iff.mp rest
    exact ⟨(Prototypes.walk_iff (gate.mp walk)).mp rfl,by intro bad; cases bad⟩
  | async =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,proto⟩ := Assign.bind_some_iff.mp rest
    exact ⟨⟨39,gate.mp proto,.inl rfl⟩,fun _ => gate.mp proto⟩

def matchesName (env : Env) (h : World) (i : ObjectId) (field x : String) : Option Unit := do
  let v ← load env.family h i field
  guard (lookup env h x = some v)

def chain (f : Frame) (a b c : String) : Option World := do
  let (.error (.object i),h) ← close f "stack" | none
  let k := f.env.family
  wrapper k h i
  matchesName f.env h i "error" a
  let .object j ← load k h i "suppressed" | none
  guard (i ≠ j)
  wrapper k h j
  matchesName f.env h j "error" b
  matchesName f.env h j "suppressed" c
  return h

theorem matched {env h i field x} (ok : matchesName env h i field x = some ()) :
    ∃ v, Reads env.family h i field v ∧ Reads env.family h env.scope x v := by
  obtain ⟨v,read,eq⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,load_iff.mp read,(looked_up (gate.mp eq)).2⟩

def Identical (f : Frame) (h : World) (i : ObjectId) (field x : String) : Prop :=
  ∃ v, Reads f.env.family h i field v ∧ Reads f.env.family h f.env.scope x v

theorem nested {f a b c h} (ok : chain f a b c = some h) :
    ∃ i j, Closed f "stack" (.error (.object i),h) ∧ i ≠ j ∧
      wrapper f.env.family h i = some () ∧ wrapper f.env.family h j = some () ∧
      Reads f.env.family h i "suppressed" (.object j) ∧
      Identical f h i "error" a ∧ Identical f h j "error" b ∧ Identical f h j "suppressed" c := by
  obtain ⟨⟨r,u⟩,out,tail⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | ok => cases tail
  | error e =>
    cases e <;> try cases tail; done
    obtain ⟨⟨⟩,outer,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨⟩,first,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨v,got,tail⟩ := Assign.bind_some_iff.mp tail
    cases v <;> try cases tail; done
    obtain ⟨_,neq,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨⟩,inner,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨⟩,second,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨⟩,third,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    exact ⟨_,_,closed out,gate.mp neq,outer,inner,load_iff.mp got,
      matched first,matched second,matched third⟩

end JsProof.Test262.ResourceEffect
