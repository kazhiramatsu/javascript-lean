import ObjectCompoundEnv
import Test262ThrowAliasObject

/-!
Use an ordinary object environment with its withEnvironment flag true. Resolution checks Symbol.unscopables before exposing a property. A reference must resolve to that object. There is no global fallback in this fragment. No function stored on the object is called.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryWith
open JsProof.Objects.Compound
open JsProof.Values (Text)
open ThrowAlias (Methods World data str field invoke)
open GeneratorMeta (ascii unpack repack)

abbrev V := Objects.Value
abbrev Action := TryFlow.Action World V
abbrev Handler := TryFlow.Handler World V

structure Literal where
  p1 : Text
  p2 : Text
  p3 : Text
  value : Text
  nan : Text
  infinity : Text
  methods : Methods
  deriving Lean.ToExpr

def Literal.object (o : Literal) : Objects.Object := { prototype := some 0, properties := [
  data "p1" (str o.p1),data "p2" (str o.p2),data "p3" (str o.p3),
  data "value" (str o.value),data "valueOf" (.object 2),data "parseInt" (.object 3),
  data "NaN" (str o.nan),data "Infinity" (str o.infinity),data "eval" (.object 4),
  data "parseFloat" (.object 5),data "isNaN" (.object 6),data "isFinite" (.object 7)] }

def Literal.initial (o : Literal) : World := ⟨[{},o.object,{},{},{},{},{},{}],o.methods⟩

def ctx (x : String) : Env.Context Methods :=
  ⟨ascii x,false,0,invoke,fun _ _ => none,fun _ _ _ => none,fun h => (.undef,h)⟩

def objectRecord := Env.Record.object 1 true

def claim (x : String) (s : World) : Option World := do
  let (.normal owner,t) ← Env.resolve (ctx x) s [objectRecord] | none
  guard (decide (owner = some objectRecord))
  pure t

def Claimed (x : String) (s t : World) :=
  Env.Resolves (ctx x) s [objectRecord] (.normal (some objectRecord),t)

theorem claimed_iff {x s t} : claim x s = some t ↔ Claimed x s t := by
  constructor
  · intro ok
    obtain ⟨⟨status,u⟩,found,ok⟩ := unpack ok
    cases status with
    | normal owner =>
      obtain ⟨_,test,eq⟩ := unpack ok
      cases eq
      cases of_decide_eq_true (GeneratorMeta.guarded test)
      exact Env.resolve_iff.mp found
    | _ => cases ok
  · intro h;exact repack (Env.resolve_iff.mpr h) rfl

def retrieve (x : String) (s : World) : Option (V × World) := do
  let t ← claim x s
  let (.normal (_,v),w) ← Env.read (ctx x) t (some objectRecord) | none
  pure (v,w)

def store (x : String) (v : V) (s : World) : Option World := do
  let t ← claim x s
  let (.normal _,w) ← Env.write (ctx x) t objectRecord v | none
  pure w

theorem store_iff {x v s w} :
    store x v s = some w ↔ ∃ t, Claimed x s t ∧
      Env.write (ctx x) t objectRecord v = some (.normal (),w) := by
  constructor
  · intro ok
    obtain ⟨t,hit,ok⟩ := unpack ok
    obtain ⟨⟨status,u⟩,set,ok⟩ := unpack ok
    cases status with
    | normal a => cases a;cases ok;exact ⟨_,claimed_iff.mp hit,set⟩
    | _ => cases ok
  · rintro ⟨_,yes,hit⟩
    exact repack (claimed_iff.mpr yes) (repack hit rfl)

theorem retrieve_owner {x s v w} (ok : retrieve x s = some (v,w)) :
    ∃ t r, Claimed x s t ∧ Env.read (ctx x) t (some objectRecord) = some (.normal (r,v),w) := by
  obtain ⟨t,hit,ok⟩ := unpack ok
  obtain ⟨⟨status,u⟩,get,ok⟩ := unpack ok
  cases status with
  | normal pair =>
    obtain ⟨r,v⟩ := pair
    cases ok
    exact ⟨_,_,claimed_iff.mp hit,get⟩
  | _ => cases ok

theorem intercept (l : Literal) :
    retrieve "p1" l.initial = some (str l.p1,l.initial) ∧
    retrieve "p2" l.initial = some (str l.p2,l.initial) ∧
    retrieve "p3" l.initial = some (str l.p3,l.initial) :=
  ⟨rfl,rfl,rfl⟩

theorem unscopable {x s t}
    (hidden : Env.has (ctx x) s objectRecord = some (.normal false,t)) :
    claim x s = none := by
  have miss : Env.resolve (ctx x) s [objectRecord] = some (.normal none,t) :=
    Env.resolve_iff.mpr (.next hidden .absent)
  unfold claim
  rw [miss]
  rfl

end JsProof.Test262.TryWith
