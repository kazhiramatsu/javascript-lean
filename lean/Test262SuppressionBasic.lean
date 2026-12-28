import Test262SuppressionRead

/-! The isConstructor probe creates a separate object. Calling the original without new still allocates an error object. Both prototype links, property flags and inherited values use the same realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

open ResourceInspect (Fields)

inductive Basic where
  | helper
  | fresh (explicit : Bool)
  | parent (proto : Bool)
  | absent (error suppressed : Bool)
  | prototype (name : String) (f : Fields)
  | frozen (ty : Values.Text) (f : Fields)
  deriving Repr, Lean.ToExpr

def original (h : World) : Option Unit := do
  expect h 2 "SuppressedError" (.object 38)
  expect h 38 "prototype" (.object 39)

def constructorProbe (h : World) : Option World := do
  expect h 2 "SuppressedError" (.object 38)
  guard (callable h 38)
  let (.normal _,t) ← ConstructorRealm.create (ordinary h).target 38 h | none
  let (_,t) ← create (ordinary t) (some 38) {} t
  return t

theorem separate :
    let u := (realm.allocate {prototype := some 39}).2
    ConstructorRealm.create (ordinary realm).target 38 realm = some (.normal 48,u) ∧
    u.extra.errorData 48 = false ∧
    ∃ t, create (ordinary u) (some 38) {} u = some (49,t) ∧
      t.extra.errorData 49 = true ∧
      t.node 49 = some (Suppressed.instanceData 39 {} none) :=
  ⟨rfl,rfl,_,rfl,rfl,rfl⟩

def instanceCheck (h : World) (i : ObjectId) : Option Unit := do
  original h
  let o ← h.node i
  guard (Prototypes.walk h 39 o.prototype h.nodes.length = some true)

theorem chain {h i} (ok : instanceCheck h i = some ()) :
    ∃ o, h.node i = some o ∧ Prototypes.leads h o.prototype 39 := by
  obtain ⟨⟨⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,walk⟩ := Assign.bind_some_iff.mp rest
  exact ⟨o,node,(Prototypes.walk_iff (gate.mp walk)).mp rfl⟩

def instanceCase (h : World) (explicit : Bool) : Option World := do
  let t ← GlobalVar.introduce 2 h (key "obj")
  let (i,u) ← create (ordinary t) (if explicit then some 38 else none) {} t
  let b ← bindVar u "obj" (.object i)
  let v ← ResourceConstruct.parent .sync b i
  expect b 2 "SuppressedError" (.object 38)
  expect b 38 "prototype" v
  if !explicit then instanceCheck b i
  return b

def parentCase (h : World) (proto : Bool) : Option World := do
  let t ← GlobalVar.introduce 2 h (key "proto")
  original t
  let v ← ResourceConstruct.parent .sync t (if proto then 39 else 38)
  let u ← bindVar t "proto" v
  if proto then
    expect u 2 "Error" (.object 40)
    expect u 40 "prototype" v
  else expect u 2 "Error" v
  return u

def prototypeOwn (h : World) (name : String) (b : Bool) : Option Unit := do
  original h
  expect h 39 "hasOwnProperty" (.object 44)
  hasOwn h 39 (key name) b

def applyBasic (h : World) : Basic → Option World
  | .helper => constructorProbe h
  | .fresh b => instanceCase h b
  | .parent p => parentCase h p
  | .absent a b => do
    prototypeOwn h "error" a
    prototypeOwn h "suppressed" b
    return h
  | .prototype name f => do
    original h
    probe h 39 (key name) f
  | .frozen ty f => do
    original h
    guard (IntrinsicType.typeOf (callable h) (.object 39) = .primitive (.text ty))
    probe h 38 (key "prototype") f

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
open ProxyCall.Read (assertionEnd)
open ResourceInspect.Parse (same)

def finish (ts : Tokens) : Option Unit := guard ts.isEmpty

def testCtor (ts : Tokens) : Option Basic := do
  let t ← take (same ++ [.word "isConstructor",.lp] ++ ctor ++ [.rp,.comma,.word "true"]) ts
  finish (← take (initHead ++ [.rp,.semi]) (← assertionEnd t))
  return .helper

def getProto := [Lexeme.word "Object",.dot,.word "getPrototypeOf",.lp]

def inst (ts : Tokens) : Option Basic := do
  let t ← take [.word "var",.word "obj",.eq] ts
  let newToken := take [.word "new"] t
  let t ← take (ctor ++ [.lp,.rp,.semi] ++ same ++ getProto ++ [.word "obj",.rp,.comma] ++ proto)
    (newToken.getD t)
  let t ← assertionEnd t
  if newToken.isNone then
    let t ← take ([.word "assert",.lp,.word "obj",.word "instanceof"] ++ ctor) t
    finish (← assertionEnd t)
  else finish t
  return .fresh newToken.isSome

def parent (ts : Tokens) : Option Basic := do
  let t ← take ([.word "var",.word "proto",.eq] ++ getProto ++ ctor) ts
  let tail := [Lexeme.dot,.word "prototype"]
  let isProto := take tail t
  let t ← take ([.rp,.semi] ++ same ++ [.word "proto",.comma,.word "Error"] ++
    if isProto.isSome then tail else []) (isProto.getD t)
  finish (← assertionEnd t)
  return .parent isProto.isSome

def own (attr : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← bool (← take (same ++ proto ++ [.dot,.word "hasOwnProperty",.lp,
    .str (ascii attr),.rp,.comma]) ts)
  return (b,← assertionEnd t)

def absent (ts : Tokens) : Option Basic := do
  let (a,t) ← own "error" ts
  let (b,t) ← own "suppressed" t
  finish t
  return .absent a b

def frozen (ts : Tokens) : Option Basic := do
  let (ty,t) ← strLit (← take (same ++ [.word "typeof"] ++ proto ++ [.comma]) ts)
  let (f,t) ← descriptor ctor "prototype" (← assertionEnd t)
  finish t
  return .frozen ty f

def propField (s : String) (ts : Tokens) : Option Basic := do
  let (f,t) ← descriptor proto s ts
  finish t
  return .prototype s f

def basic (ts : Tokens) : Option Basic :=
  testCtor ts <|> inst ts <|> parent ts <|> absent ts <|> frozen ts <|>
    propField "constructor" ts <|> propField "message" ts <|> propField "name" ts

end Parse

end JsProof.Test262.Suppression
