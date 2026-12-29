import Test262LiteralKeysSyntax

/-!
A method is entered through its allocated closure identity. @@toPrimitive is inspected before falling back to toString. The conversion of the key and a subsequent read of shared storage are deliberately separate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)

def install (h : Store) (home : ObjectId) (name : Text) (kind : LiteralMethod.Kind)
    (strict : Bool) (action : Action) : Option Store := do
  let c : Closure Action := ⟨home,kind,strict,if kind == .setter then 1 else 0,action⟩
  let (f,t) ← LiteralMethod.install h name c
  let u := {t with extra := {t.extra with methods := (f,c)::t.extra.methods}}
  pure (log u (.method f kind name))

theorem closure {h i name k strict a t}
    (ok : install h i name k strict a = some t) :
    ∃ f u c, LiteralMethod.install h name c = some (f,u) ∧
      c.home = i ∧ c.kind = k ∧ c.body = a ∧ retrieve f t.extra.methods = some c ∧
      t.extra.trace = u.extra.trace ++ [.method f k name] := by
  obtain ⟨⟨f,u⟩,registered,ok⟩ := unpack ok
  cases ok
  exact ⟨f,u,_,registered,rfl,rfl,rfl,LiteralMethod.registered ..,rfl⟩

def assign (h : Store) (v : V) : Store := {h with extra := {h.extra with shared := v}}

def effect (h : Store) (f receiver : ObjectId) (args : List V) : Option (V × Store) := do
  let c ← retrieve f h.extra.methods
  let t := log h (.call f receiver args)
  match c.body,args with
  | .getter s,[] => pure (text s,t)
  | .setter,[v] => pure (.undef,assign t v)
  | .coerce s ret,[] =>
    pure (text ret,log (assign t (text s)) (.converted receiver h.extra.shared (text s)))
  | _,_ => none

theorem converted {h f c s ret} (ok : retrieve f h.extra.methods = some c)
    (body : c.body = .coerce s ret) (receiver : ObjectId) :
    ∃ t, effect h f receiver [] = some (text ret,t) ∧ t.extra.shared = text s ∧
      t.extra.trace = h.extra.trace ++
        [.call f receiver [],.converted receiver h.extra.shared (text s)] := by
  cases c with
  | mk home kind strict arity action =>
    change action = _ at body
    cases body
    let u := log h (.call f receiver [])
    let t := log (assign u (text s)) (.converted receiver h.extra.shared (text s))
    refine ⟨t,repack ok rfl,rfl,?_⟩
    change (h.extra.trace ++ _) ++ _ = _
    rw [List.append_assoc]
    rfl

def invalid (h : Store) : Objects.Outcome State V :=
  (.normal .undef,{h with extra := {h.extra with valid := false}})

def calls : Objects.Calls State := fun f self args h =>
  match self with
  | .object receiver =>
    match effect h f receiver args with
    | some (v,t) => (.normal v,t)
    | none => invalid h
  | _ => invalid h

theorem call_ok {f i args h v t} (ok : calls f (.object i) args h = (.normal v,t))
    (valid : t.extra.valid = true) : effect h f i args = some (v,t) := by
  rw [calls] at ok
  cases yes : effect h f i args with
  | none => rw [yes] at ok; cases ok; cases valid
  | some r => obtain ⟨x,u⟩ := r; rw [yes] at ok; cases ok; rfl

def ops : Objects.Conversion.Operations State where
  get := fun h i k => Objects.get calls h i k (.object i) h.nodes.length
  callable := fun h f => match f with
    | .object id => (retrieve id h.extra.methods).isSome
    | _ => false
  call := fun h f self args => do
    let .object id := f | none
    let .object receiver := self | none
    let (v,t) ← effect h id receiver args
    pure (.normal v,t)

def coerce (h : Store) (i : ObjectId) : Option (Text × Store) := do
  let (.normal (.primitive (.text s)),t) ←
    Objects.Conversion.Exotic.fromObject ops 1 h i (some .string) | none
  guard t.extra.valid
  pure (s,t)

theorem coerce_sound {h id s t} (ok : coerce h id = some (s,t)) :
    Objects.Conversion.Exotic.FromObject ops 1 h id (some .string) (.normal (text s),t) ∧
      t.extra.valid = true := by
  obtain ⟨⟨r,u⟩,found,endResult⟩ := unpack ok
  cases r with
  | normal v =>
    cases v with
    | primitive d =>
      cases d with
      | text units =>
        obtain ⟨_,valid,last⟩ := unpack endResult
        cases last
        exact ⟨Objects.Conversion.Exotic.fromObject_iff.mp found,GeneratorMeta.guarded valid⟩
      | _ => cases endResult
    | _ => cases endResult
  | _ => cases endResult

end JsProof.Test262.LiteralKeys
