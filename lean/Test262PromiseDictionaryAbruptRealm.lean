import Test262PromiseDictionaryAbruptRead
import Test262PromiseSurfaceRealm
import ObjectProxyDispatch
import ObjectDefineOwn

/-!
Only the installed callback throws the preallocated error. Getter, method and proxy dispatch receive the computed this and argument list. IDs 19–27 are distinct projected locations in the Promise realm. The unused slots hold no observable state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (fn functionProto)
open PromiseSurface (ctor proto)
def errorId : ObjectId := 19
def poisonId : ObjectId := 20
def nativeId : ObjectId := 21
def customId : ObjectId := 22
def promiseId : ObjectId := 23
def targetId : ObjectId := 24
def handlerId : ObjectId := 25
def proxyId : ObjectId := 26
def rejectId : ObjectId := 27

def plain : Object := {prototype:=some 0}
def pending : Object := {prototype:=some proto}
def resolveField : Key := key "resolve"
def thenField : Key := key "then"
def k : Key := key "key"
def rejectField : Descriptor := .fresh (.object poisonId)
def builtin := PromiseSurface.constructorObject.put resolveField
  (.data (.object nativeId) true false true)

def constructor : Site → Option Object
  | .getResolve => Properties.define builtin resolveField {getter:=some (some poisonId)}
  | .callResolve => Properties.define builtin resolveField {value:=some (.object poisonId)}
  | _ => some builtin

def inner : Site → Option Object
  | .getThen => Properties.define pending thenField {getter:=some (some poisonId)}
  | .callThen => Properties.define pending thenField {value:=some (.object poisonId)}
  | _ => some pending

def base : Site → Option Object
  | .read => Properties.define plain k {getter:=some (some poisonId),enumerable:=some true,configurable:=some true}
  | .finalResolve | .keys => some plain
  | .getThen | .callThen => some (plain.put k (.fresh (.object promiseId)))
  | _ => some (plain.put k (.fresh (num 1)))

def handler : Site → Object
  | .keys => plain.put (key "ownKeys") rejectField
  | .descriptor => plain.put (key "getOwnPropertyDescriptor") rejectField
  | _ => plain

def Site.input : Site → ObjectId
  | .keys | .descriptor => proxyId
  | _ => targetId

def Site.receiver : Site → ObjectId
  | .finalResolve => customId
  | _ => ctor

inductive Event where
  | getResolve (owner : ObjectId)
  | keys (input : ObjectId)
  | trap (handler : ObjectId) (name : Key)
  | descriptor (input : ObjectId) (name : Key)
  | read (input : ObjectId) (name : Key)
  | reserve (name : Key)
  | cast (this : V) (value : V)
  | createPair (index : Nat)
  | getThen (promise : ObjectId)
  | enter (fn : ObjectId) (receiver : V) (args : List V)
  | result (id : ObjectId)
  deriving DecidableEq, Repr

abbrev Memory := Heap (List Event)
def record (h : Memory) (e : Event) : Memory := {h with extra:=h.extra ++ [e]}

def heap (site : Site) : Option Memory := do
  let h := (PromiseSurface.initial .plain).heap.setNode ctor (← constructor site)
  let custom := (fn functionProto "Constructor" 1).put resolveField (.fresh (.object nativeId))
  let cells := [plain,fn functionProto "" 0,fn functionProto "resolve" 1,custom,
    ← inner site,← base site,handler site,plain,fn functionProto "" 1]
  return ⟨h.nodes ++ cells,[]⟩

theorem get_descriptor : Properties.Applied builtin resolveField
    {getter:=some (some poisonId)}
    (builtin.put resolveField (.accessor (some poisonId) none false true)) :=
  Properties.define_iff.mp (by rfl)

theorem inner_descriptor : Properties.Applied pending thenField
    {value:=some (.object poisonId)}
    (pending.put thenField (.data (.object poisonId) false false false)) :=
  Properties.define_iff.mp (by rfl)

def raising {A : Type} (f : ObjectId) (receiver : V) (args : List V) (h : Memory) :
    Outcome (List Event) A :=
  if f = poisonId then
    (.throwValue (.object errorId),record h (.enter f receiver args))
  else (.typeError,h)

def calls : Calls (List Event) := raising

def inspect (h : Memory) (i : ObjectId) (name : Key) :
    Outcome (List Event) (Option ObjectId) :=
  let start := record h (.trap i name)
  match Objects.get calls start i name (.object i) start.nodes.length with
  | some (.normal (.object f),after) => (.normal (some f),after)
  | some (.normal (.primitive .undef),after) => (.normal none,after)
  | some (.throwValue e,after) => (.throwValue e,after)
  | _ => (.typeError,start)

def fromKey : Key → V
  | .string t => .primitive (.text t)
  | .symbol n => .symbol n

def hooks : Proxies.Hooks (List Event) :=
  {Proxies.inert with
    link := fun _ i => if i = proxyId then .live targetId handlerId else .ordinary
    lookup := fun h i m => match m with
      | .keys => inspect h i (key "ownKeys")
      | .own => inspect h i (key "getOwnPropertyDescriptor")
      | _ => (.typeError,h)
    keys := fun h f owner target => raising f (.object owner) [.object target] h
    own := fun h f owner target name => raising f (.object owner) [.object target,fromKey name] h}

def read (h : Memory) (i : ObjectId) (name : Key) :=
  Proxies.get hooks calls h i name (.object i)

theorem no_return {A : Type} (h : Memory) (this : V) (args : List V) :
    raising (A:=A) poisonId this args h =
      (.throwValue (.object errorId),record h (.enter poisonId this args)) := rfl
end JsProof.Test262.PromiseDictionaryAbrupt
