import ObjectIntlInstance
import Test262IntlSurfaceData
import Test262GeneratorMetaRealm
import ObjectLineage
import Test262IntrinsicIntegrityRules

/-!
ECMA-402 (2026) §§8, 10–19. A fresh intrinsic realm projected to the selected service and its constructor, prototype and Object and Function ancestry. Tag descriptors use the same sites as the Intl metadata profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)
open GeneratorMeta (fn hidden)
def arity : Service → Nat
  | .display => 2
  | .locale => 1
  | _ => 0

def entry (s : Service) : Properties.Method := ⟨["Intl"],s.name,s.name,arity s⟩

theorem registered (s : Service) : entry s ∈ IntlAPI.constructors := by
  cases s <;> repeat' first | exact .head _ | refine .tail _ ?_

def objectProto : ObjectId := 0
def functionProto : ObjectId := 1
def global : ObjectId := 2
def root : ObjectId := 3
def ctor : ObjectId := 4
def proto : ObjectId := 5
def objectCtor : ObjectId := 6
def functionCtor : ObjectId := 7
def symbolCtor : ObjectId := 8
def toStringId : ObjectId := 9
def callId : ObjectId := 10
def tagKey := Key.symbol 0

def plain : Object := {prototype:=some objectProto}
def tag (s : Option String) := (IntlSurface.Site.tag s).slot 0 |>.descriptor
def names (s : Service) : Object :=
  {plain with properties:=[hidden s.name (.object ctor) true,(tagKey,tag none)]}
def classPrototype (s : Service) : Object :=
  {plain with properties:=[hidden "constructor" (.object ctor) true,(tagKey,tag (some s.name))]}
def constructor (s : Service) :=
  fn functionProto s.name (arity s) [GeneratorMeta.link proto false]

def initial (s : Service) : Store :=
  ⟨[{properties:=[hidden "toString" (.object toStringId) true]},
    plain.put (key "call") (.data (.object callId) true false true),
    {plain with properties:=[hidden "Intl" (.object root) true,hidden "Object" (.object objectCtor) true,
      hidden "Function" (.object functionCtor) true,hidden "Symbol" (.object symbolCtor) true]},
    names s,constructor s,classPrototype s,
    fn functionProto "Object" 1 [GeneratorMeta.link objectProto false],
    fn functionProto "Function" 1 [GeneratorMeta.link functionProto false],
    fn functionProto "Symbol" 0 [(key "toStringTag",.data (.symbol 0) false false false)],
    fn functionProto "toString" 0,fn functionProto "call" 1],()⟩

def calls : Calls Unit := fun _ _ _ h => (.typeError,h)

def read (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  decide (Objects.get calls h i k (.object i) h.nodes.length = some (.normal v,h))

def access (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  Get calls h i k (.object i) h.nodes.length (.normal v,h)

theorem reads {h i k v} (ok : read h i k v = true) : access h i k v :=
  get_iff.mpr (of_decide_eq_true ok)

def bound (s : Service) (h : Store) :=
  read h global (key "Intl") (.object root) && read h root (key s.name) (.object ctor) &&
  read h ctor (key "prototype") (.object proto)

structure Selected (s : Service) (h : Store) : Prop where
  listed : entry s ∈ IntlAPI.constructors
  globalName : access h global (key "Intl") (.object root)
  constructorName : access h root (key s.name) (.object ctor)
  prototype : access h ctor (key "prototype") (.object proto)

theorem selected {s h} (ok : bound s h = true) : Selected s h := by
  rw [bound,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨registered _,reads ok.1.1,reads ok.1.2,reads ok.2⟩

def localRealm : ConstructorRealm.Realm := ⟨objectProto,functionProto⟩
def ops (h : Store) : ConstructorRealm.Ops Unit :=
  ⟨calls,fun i => if i = ctor then some localRealm else none,h.nodes.length⟩

def instanceOf (s : Service) (r : Request) (h : Store) : Option (ObjectId × Store) := do
  let (.normal i,t) ← Intl.construct (ops h) (fun _ => proto) s r ctor h | none
  return (i,t)

theorem actual {s r h i t} (ok : instanceOf s r h = some (i,t)) :
    Intl.Created (ops h) (fun _ => proto) s r ctor h i t := by
  obtain ⟨⟨result,u⟩,source,ok⟩ := unpack ok
  cases result with
  | typeError | throwValue => cases ok
  | normal => cases ok; exact Intl.created source

theorem allocation {s r h i t} (active : Selected s h) (ok : instanceOf s r h = some (i,t)) :
    h.allocate (ConstructorRealm.instanceObject proto) = (i,t) ∧ h.node i = none ∧
    t.node i = some (ConstructorRealm.instanceObject proto) := by
  have legal := (actual ok).admitted
  have get : Get (ops h).calls h ctor ConstructorRealm.protoKey (.object ctor)
      (ops h).fuel (.normal (.object proto),h) := active.prototype
  have chosen := Intl.chosen (fallback:=fun _ => proto) legal (ConstructorRealm.own_object get)
  unfold instanceOf at ok
  rw [chosen] at ok
  cases ok
  exact ⟨rfl,h.allocate_fresh (ConstructorRealm.instanceObject proto),
    h.node_allocate (ConstructorRealm.instanceObject proto)⟩

end JsProof.Test262.IntlConstruction
