import Test262ResourceEffectCall

/-! Argument values are evaluated after method resolution. An accessor is a callable descriptor, and registration reads it using ordinary Get. A call to the stored method cannot look up the getter again. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

def install (s : Frame) (i : ObjectId) (item : Hook) : Option Frame := do
  let o ← s.heap.node i
  let (k,d,t) := match item with
    | .method k code =>
      let (f,t) := addClosure s code
      (k,Descriptor.fresh (.object f),t)
    | .getter k g =>
      let (f,t) := addGetter s g
      (k,Descriptor.accessor (some f) none true true,t)
  guard (load s.env.family s.heap 2 "Symbol" = some (.object 19))
  guard (load s.env.family s.heap 19 (ResourceStack.disposeSymbol k) = some (.symbol (marker k)))
  let sym := Key.symbol (marker k)
  guard (o.own sym).isNone
  return {t with heap := t.heap.setNode i (o.put sym d)}

def literal (s : Frame) (r : Literal) : Option (V × Frame) := do
  let o := match r.field with
    | some (name,v) => plain.put (key name) (.fresh v)
    | none => plain
  let (i,h) := s.heap.allocate o
  let f ← r.hooks.foldlM (fun f => install f i) {s with heap := h}
  return (.object i,f)

def value (s : Frame) : ValueExpr → Option (V × Frame)
  | .literal v => some (v,s)
  | .name x => do return (← lookup s.env s.heap x,s)
  | .fresh r => literal s r
  | .closure c =>
    let (i,f) := addClosure s c
    some (.object i,f)

def arguments (s : Frame) (method : String) : List ValueExpr → Option (Resources.Request × Frame)
  | [a] => do
    let (v,t) ← value s a
    if method = "use" then return (.use v,t)
    if method = "defer" then return (.defer v,t)
    none
  | [a,b] => do
    guard (method = "adopt")
    let (v,t) ← value s a
    let (fn,u) ← value t b
    return (.adopt v fn,u)
  | _ => none

theorem left_first {s a b r u} (ok : arguments s "adopt" [a,b] = some (r,u)) :
    ∃ v t fn, value s a = some (v,t) ∧ value t b = some (fn,u) ∧ r = .adopt v fn := by
  obtain ⟨⟨v,t⟩,l,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨fn,w⟩,r',last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨v,t,fn,l,r',rfl⟩

def methodId : String → Option ObjectId
  | "move" => some 7
  | "defer" => some 9
  | "adopt" => some 10
  | "use" => some 8
  | "dispose" | "disposeAsync" => some 6
  | _ => none

def resolve (s : Frame) (name method : String) : Option ObjectId := do
  let i ← ref s.env s.heap name
  let j ← methodId method
  guard (load s.env.family s.heap i method = some (.object j))
  return i

theorem resolved {s name method i} (ok : resolve s name method = some i) :
    Reads s.env.family s.heap s.env.scope name (.object i) ∧
    ∃ j, methodId method = some j ∧ Reads s.env.family s.heap i method (.object j) := by
  obtain ⟨a,r,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨j,y,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨v,got,made⟩ := Assign.bind_some_iff.mp r
  cases v <;> cases made
  exact ⟨(looked_up got).2,j,y,load_iff.mp (gate.mp test)⟩

def register (s : Frame) (name m : String) (args : List ValueExpr) : Option Frame := do
  let i ← resolve s name m
  let (r,t) ← arguments s m args
  let (.ok _,u) ← Resources.register (hooks t.env) t.env.family (.object i) r t.heap | none
  return {t with heap := u}

structure Registered (s : Frame) (name m : String) (args : List ValueExpr) (u : Frame) : Prop where
  phases : ∃ i r t v, resolve s name m = some i ∧ arguments s m args = some (r,t) ∧
    Resources.register (hooks t.env) t.env.family (.object i) r t.heap = some (.ok v,u.heap) ∧
    u.env = t.env

theorem registered {s x m args u} (ok : register s x m args = some u) :
    Registered s x m args u := by
  obtain ⟨i,get,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,t⟩,a,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,h⟩,recorded,last⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | error => cases last
  | ok v => cases last; exact ⟨i,r,t,v,get,a,recorded,rfl⟩

def move (s : Frame) (x : String) : Option (V × Frame) := do
  let i ← resolve s x "move"
  let (.ok j,t) := Resources.move s.env.family 4 (.object i) s.heap | none
  return (.object j,{s with heap := t})

def freshStack (s : Frame) (k : Family) : Option (V × Frame) := do
  guard (k = s.env.family)
  let (i,h) ← ResourceConstruct.instanceObject k s.heap
  return (.object i,{s with heap := h})

def initValue (s : Frame) : Decl → Option (V × Frame)
  | .stack k => freshStack s k
  | .array => do
    let (v,t) ← makeArray s.heap []
    return (v,{s with heap := t})
  | .snapshot => do
    let (v,t) ← Log.run s.env s.heap "disposed" none
    return (v,{s with heap := t})
  | .exception => do
    let (v,t) ← exception s.env s.heap
    return (v,{s with heap := t})
  | .cell value => do return (← source s.env s.heap value,s)
  | .init v => value s v
  | .move x => move s x

def initializeVar (s : Frame) (x : String) (v : Decl) : Option Frame := do
  let (a,t) ← initValue s v
  assign t x a

end JsProof.Test262.ResourceEffect
