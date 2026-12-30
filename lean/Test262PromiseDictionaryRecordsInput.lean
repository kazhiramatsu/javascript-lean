import Test262PromiseDictionaryRecordsRead
import Test262PromiseDictionaryInputs
import Test262PromiseDictionaryCheck
import ObjectDefineOwn

/-!
Allocate input objects and native promises, retaining local object and symbol identities. Literal creation, DefineProperty and assignment are separate. Only fresh properties on the admitted ordinary receivers can be assigned here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryRecords
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary.Inputs (World immediate realm error plain calls poison)
open GeneratorMeta (fn functionProto)
def bindObject (s : World) (name : String) : World :=
  let (id,t) := s.heap.allocate plain
  {s with heap:=t,env:=(name,Objects.Value.object id)::s.env}

def initial : Locals → World
  | .empty => {}
  | .object => bindObject {} "obj"
  | .pair => bindObject (bindObject {} "obj1") "obj2"
  | .symbols => {env:=[("sym",.symbol 0),("hiddenSym",.symbol 1)]}
  | .saved => {env:=[("error",.object error)]}

def create (s : World) (p : Promise) : Option (ObjectId × World) := do
  let v ← p.arg.get ⟨s.heap,s.env,0,false⟩
  let x ← PromiseDictionaryNative.wrapped v
  immediate s p.reject x

def container (s : World) (o : Object) : ObjectId × World :=
  let (i,h) := s.heap.allocate o
  (i,{s with heap:=h})

def callable (s : World) : ObjectId × World :=
  let (prototype,h) := container s plain
  let body := fn functionProto "fn" 0 [GeneratorMeta.link prototype true]
  let (id,t) := container h body
  let proto := plain.put (key "constructor") (.data (.object id) true false true)
  (id,{t with heap:=t.heap.setNode prototype proto})

def base (s : World) : Origin → Option (ObjectId × World)
  | .literal | .proxy => some (container s plain)
  | .bare => some (container s {})
  | .function => some (callable s)
  | .inherited p => do
    let (id,t) ← create s p
    let (parent,t) := container t (plain.put (key "inherited") (.fresh (.object id)))
    return container t {prototype:=some parent}

def Field.key : Field → Key
  | .data k _ | .define k .. | .assign k _ | .poison k _ => k

def define (s : World) (target : ObjectId) (o : Object) (k : Key) (fields : Properties.Fields) :
    Option World := do
  let changed ← Properties.define o k fields
  return {s with heap:=s.heap.setNode target changed}

def install (target : ObjectId) (s : World) (f : Field) : Option World := do
  let o ← s.heap.node target
  let k := f.key
  guard ((o.own k).isNone && PromiseDictionary.Check.allowed ⟨s.heap,s.env,target,false⟩ k)
  match f with
  | .data _ p =>
    let (v,t) ← create s p
    return {t with heap:=t.heap.setNode target (o.put k (.fresh (.object v)))}
  | .assign _ p =>
    let (v,t) ← create s p
    let (.normal true,heap) ← Objects.set calls t.heap target k (.object v)
      (.object target) t.heap.nodes.length | none
    return {t with heap}
  | .define _ p e c =>
    let (v,t) ← create s p
    define t target o k {value:=some (.object v),enumerable:=some e,configurable:=some c}
  | .poison _ e =>
    define s target o k {getter:=some (some poison),enumerable:=some e,configurable:=some true}

def populate (target : ObjectId) (s : World) : List Field → Option World
  | [] => some s
  | f::fields => do populate target (← install target s f) fields

def allocate (source : Source) : Option (ObjectId × World) := do
  let (target,s) ← base (initial source.locals) source.origin
  return (target,← populate target s source.fields)

theorem different_symbols : (initial .symbols).env =
    [("sym",.symbol 0),("hiddenSym",.symbol 1)] ∧
    Objects.Value.symbol 0 ≠ .symbol 1 := ⟨rfl,by decide⟩

theorem different_objects : (initial .pair).env =
    [("obj2",.object 11),("obj1",.object 10)] ∧ Objects.Value.object 10 ≠ .object 11 :=
  ⟨rfl,by decide⟩

theorem hidden_function_metadata :
    let pair := callable {}
    ∃ o, pair.2.heap.node pair.1 = some o ∧
      o.own (key "name") = some (.data (str "fn") false false true) ∧
      o.own (key "length") = some (.data (num 0) false false true) ∧
      o.own (key "prototype") = some (.data (.object 10) true false false) :=
  ⟨_,rfl,rfl,rfl,rfl⟩
end JsProof.Test262.PromiseDictionaryRecords
