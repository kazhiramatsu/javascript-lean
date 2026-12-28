import Test262LiteralProtoRealm

/-!
The same name is reused for a data property, four kinds of method and a paired accessor. Object.getOwnPropertyDescriptor creates a distinct ordinary descriptor object. The direct calls desc.get() and desc.set() use this object as receiver, supply no arguments, and return the function results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
open Values (Text)
open Objects (Heap Object Descriptor ObjectId Key)
open GeneratorMeta (num flag key ascii fn unpack repack objectProto functionProto)
open LiteralMethod (Probe Closure Registry fresh own value retrieve)
open Objects.Properties (Fields Applied)
def method (strict : Bool) (h : Store) (i : ObjectId) (k : LiteralMethod.Kind)
    (ret : Option Nat) : Option Store := do
  let arity := if k == .setter then 1 else 0
  let c : Closure (Option Nat) := ⟨i,k,strict,arity,ret⟩
  let (f,t) ← LiteralMethod.install h proto c
  let u := {t with extra := {t.extra with methods := (f,c)::t.extra.methods}}
  pure (log u (.method k f))

theorem registered {strict h i k ret t} (ok : method strict h i k ret = some t) :
    ∃ c f u v, c = LiteralMethod.Closure.mk i k strict (if k == .setter then 1 else 0) ret ∧
      LiteralMethod.reserve h proto c.arity k = (f,u) ∧
      LiteralMethod.Defined u i magic (k.fields f) v ∧
      retrieve f t.extra.methods = some c ∧ t.extra.trace = v.extra.trace ++ [.method k f] := by
  obtain ⟨⟨f,w⟩,added,ok⟩ := unpack ok
  cases ok
  obtain ⟨u,allocated,defined⟩ := LiteralMethod.install_iff.mp added
  exact ⟨_,f,u,w,rfl,allocated,defined,LiteralMethod.registered ..,rfl⟩

def repeated (strict : Bool) (g s : Nat) : Option (ObjectId × Store) := do
  let (i,h) := initial.allocate fresh
  let null := Objects.Value.primitive .null
  let h ← field h i false proto null
  let h ← field h i false (ascii "__proto_") null
  let h ← field h i false (ascii "__proto") null
  let h ← field h i false (ascii "_proto__") null
  let h ← field h i false (ascii "proto__") null
  let h ← field h i true proto null
  let h ← method strict h i .ordinary none
  let h ← method strict h i .generator none
  let h ← method strict h i .asyncMethod none
  let h ← method strict h i .asyncGenerator none
  let h ← method strict h i .getter (some g)
  let h ← method strict h i .setter (some s)
  pure (i,h)

def keyFor (k : LiteralMethod.Kind) : Option Key :=
  match k with
    | .getter => some (key "get")
    | .setter => some (key "set")
    | _ => none

def call (h : Store) (receiver : ObjectId) (k : LiteralMethod.Kind) : Option (V × Store) := do
  let label ← keyFor k
  let .object f ← value h receiver label | none
  let c ← retrieve f h.extra.methods
  guard (c.kind = k)
  let result ← c.body
  let v := num result
  pure (v,log h (.called f receiver [] .undef v))

theorem called {h receiver k v t} (ok : call h receiver k = some (v,t)) :
    ∃ f c n label, value h receiver label = some (.object f) ∧
      retrieve f h.extra.methods = some c ∧ c.kind = k ∧ c.body = some n ∧ v = num n ∧
      t = log h (.called f receiver [] .undef v) := by
  obtain ⟨label,_,ok⟩ := unpack ok
  obtain ⟨f,ref,ok⟩ := unpack ok
  cases f with
  | object id =>
    obtain ⟨c,got,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨n,body,ok⟩ := unpack ok
    cases ok
    have eq : c.kind = k := by
      by_cases eq : c.kind = k
      · exact eq
      · rw [guard,ite_eq_right eq] at same; cases same
    exact ⟨id,c,n,label,ref,got,eq,body,rfl,rfl⟩
  | _ => cases ok

def descriptor (h : Store) (i : ObjectId) : Option (ObjectId × Store) := do
  let (.normal (.object j),t) ← IntrinsicOwn.getOwnDescriptor h i objectProto magic | none
  pure (j,t)

theorem descriptor_fresh {h i j t} (ok : descriptor h i = some (j,t)) :
    ∃ d, own h i magic = some d ∧ IntrinsicOwn.Fresh h t objectProto j d := by
  cases node : h.node i with
  | none => unfold descriptor IntrinsicOwn.getOwnDescriptor at ok; rw [node] at ok; cases ok
  | some o =>
    unfold descriptor at ok
    cases desc : o.own magic with
    | none => rw [IntrinsicOwn.missing node desc] at ok; cases ok
    | some d =>
      obtain ⟨j,u,got,fresh⟩ := IntrinsicOwn.returned node desc objectProto
      rw [got] at ok
      cases ok
      exact ⟨d,repack node desc,fresh⟩

end JsProof.Test262.LiteralProto
