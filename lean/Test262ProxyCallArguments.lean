import Test262ProxyCallRoute

/-!
Prepare the arguments of all thirteen Proxy internal methods.
FromPropertyDescriptor and CreateArrayFromList allocate new identities.
No conversion of a missing field to an explicit undefined is performed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def includeField (o : Object) (x : String) : Option V → Object
  | some v => o.put (key x) (.fresh v)
  | none => o

def descriptorObject (d : Properties.Fields) : Object :=
  let o := includeField dataObject "value" d.value
  let o := includeField o "writable" (d.writable.map flag)
  let o := includeField o "enumerable" (d.enumerable.map flag)
  includeField o "configurable" (d.configurable.map flag)

def Operation.tail (s : StoreState) : Operation → List V × StoreState
  | .read k receiver => ([fromKey k,.object receiver],s)
  | .write k v receiver => ([fromKey k,v,.object receiver],s)
  | .own k | .has k | .remove k => ([fromKey k],s)
  | .define k d =>
    let (i,t) := s.fresh (descriptorObject d)
    ([fromKey k,.object i],t)
  | .reparent base => ([.object base],s)
  | .apply ctx vs =>
    let (i,t) := s.dense vs
    ([ctx,.object i],t)
  | .construct vs newTarget =>
    let (i,t) := s.dense vs
    ([.object i,.object newTarget],t)
  | .keys _ | .proto | .extensible | .prevent => ([],s)

def Operation.arguments (s : StoreState) (op : Operation) : List V :=
  .object s.target :: (op.tail s).1

def Operation.called (s : StoreState) (op : Operation) : Event :=
  .call op.method (.object s.handler) (op.arguments s)

def Operation.frame (w : World) (op : Operation) : Option Frame :=
  enter (op.tail w.store).2 w.active (op.arguments w.store)

theorem arguments_target (s : StoreState) (op : Operation) :
    (op.arguments s).head? = some (.object s.target) := rfl

theorem call_this {w op f} (hit : Operation.frame w op = some f) :
    f.self = some (.object w.store.handler) := by
  rw [Operation.frame,enter] at hit
  obtain ⟨_,_,hit⟩ := unpack hit
  cases hit
  cases op <;> rfl

theorem apply_args (s : StoreState) (ctx : V) (vs : List V) :
    (Operation.apply ctx vs).called s =
      .call .apply (.object s.handler) [.object s.target,ctx,.object s.heap.nodes.length] := rfl

theorem construct_args (s : StoreState) (args : List V) (nt : ObjectId) :
    (Operation.construct args nt).called s =
      .call .construct (.object s.handler) [.object s.target,.object s.heap.nodes.length,
        .object nt] := rfl

theorem define_args (s : StoreState) (k : Key) (d : Properties.Fields) :
    (Operation.define k d).called s =
      .call .defineProperty (.object s.handler) [.object s.target,fromKey k,
        .object s.heap.nodes.length] := rfl

theorem write_args (s : StoreState) (k : Key) (v : V) (receiver : ObjectId) :
    (Operation.write k v receiver).called s =
      .call .set (.object s.handler) [.object s.target,fromKey k,v,.object receiver] := rfl

theorem read_args (s : StoreState) (k : Key) (receiver : ObjectId) :
    (Operation.read k receiver).called s =
      .call .get (.object s.handler) [.object s.target,fromKey k,.object receiver] := rfl
end JsProof.Test262.ProxyCall
