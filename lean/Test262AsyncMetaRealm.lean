import Test262GeneratorMetaGraph

/-!
ECMA-262 (2025) §§27.1.5, 27.4 and 27.6.1. The async graph uses
the shared generator allocator's role indices but different prototype
objects, names, toStringTag values and the @@asyncIterator identity
method. No synchronous next operation is exposed to the source reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open Objects
open GeneratorMeta (Store World Helpers Role Code Method V key fn link hidden tagged
  methodSlot methodObject objectProto functionProto iteratorProto functionCtor generatorCtor
  generatorBase generatorProto poison)

def identityMethod : ObjectId := 11
def selfKey : Key := .symbol 1

def asyncIterator : Object :=
  {prototype := some objectProto,
    properties := [(selfKey,.data (.object identityMethod) true false true)]}

def baseObject : Object :=
  {prototype := some functionProto,
    properties := [hidden "constructor" (.object generatorCtor),link generatorProto false true,
      tagged "AsyncGeneratorFunction"]}

def prototype : Object :=
  {prototype := some iteratorProto,
    properties := [hidden "constructor" (.object generatorBase),methodSlot .next,
      methodSlot .leave,methodSlot .raise,tagged "AsyncGenerator"]}

def heap : Store :=
  {extra := ()
   nodes := [
      {},
      fn objectProto "" 0 [hidden "constructor" (.object functionCtor) true,
        (key "caller",poison),(key "arguments",poison)],
      asyncIterator,
      fn functionProto "Function" 1 [link functionProto false],
      fn functionCtor "AsyncGeneratorFunction" 1 [link generatorBase false],
      baseObject,prototype,
      methodObject .next,methodObject .leave,methodObject .raise,
      {prototype := some functionProto,extensible := false},
      fn functionProto "[Symbol.asyncIterator]" 0]}

def initial (helpers : Helpers) : World :=
  {helpers,heap,slots := [(identityMethod,.builtIn)],symbol := 2}

variable (helper : Helpers)

theorem constructor_graph :
    (initial helper).role generatorCtor = .generatorCtor ∧
    (initial helper).parent generatorCtor = some (.object functionCtor) ∧
    (initial helper).parent generatorBase = some (.object functionProto) ∧
    (initial helper).data generatorCtor (key "prototype") = some (.object generatorBase) ∧
    (initial helper).data generatorBase (key "constructor") = some (.object generatorCtor) ∧
    (initial helper).data generatorBase (key "prototype") = some (.object generatorProto) ∧
    (initial helper).data generatorProto (key "constructor") = some (.object generatorBase) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem base_capabilities :
    (initial helper).role generatorBase = .plain ∧
    ((initial helper).role generatorBase).callable = false ∧
    ((initial helper).role generatorBase).constructible = false ∧
    (initial helper).has generatorBase (key "name") = some false ∧
    (initial helper).has generatorBase (key "length") = some false ∧
    (initial helper).data generatorBase (key "name") = some (GeneratorMeta.str "") ∧
    (initial helper).data generatorBase (key "length") = some (GeneratorMeta.num 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ordinary_metadata (m : Method) (call : Calls Unit) :
    prototype.own (key m.name) = some (.data (.object m.id) true false true) ∧
    ((initial helper).role m.id).callable = true ∧
    ((initial helper).role m.id).constructible = false ∧
    Get call (initial helper).heap generatorProto (key m.name) (.object generatorProto) 12
      (.normal (.object m.id),(initial helper).heap) := by
  cases m <;> exact ⟨rfl,rfl,rfl,GeneratorMeta.data_get (h := initial helper) rfl call⟩

theorem inherited_identity (call : Calls Unit) :
    Get call (initial helper).heap generatorProto selfKey (.object generatorProto) 12
      (.normal (.object identityMethod),(initial helper).heap) ∧
    asyncIterator.own selfKey = some (.data (.object identityMethod) true false true) ∧
    selfKey ≠ GeneratorMeta.tag ∧
    (initial helper).role identityMethod = .builtIn :=
  ⟨GeneratorMeta.data_get (h := initial helper) rfl call,rfl,by decide,rfl⟩

theorem fresh (h : World) (name : String) (code : Code) :
    let (i,t) := h.generator name code
    ∃ p f proto, p ≠ i ∧ h.heap.node p = none ∧ h.heap.node i = none ∧
      t.heap.node p = some proto ∧ t.heap.node i = some f ∧
      f.prototype = some generatorBase ∧ proto.prototype = some generatorProto ∧
      f.own (key "prototype") = some (.data (.object p) true false false) ∧
      (t.role i).callable = true ∧ (t.role i).constructible = false := by
  obtain ⟨p,distinct,newP,newF,atP,atF,_,role⟩ := GeneratorMeta.generated h name code
  dsimp only
  refine ⟨p,_,_,distinct,newP,newF,atP,atF,rfl,rfl,GeneratorMeta.generator_slot ..,?_⟩
  change (h.generator name code).2.role (h.generator name code).1 = .generator code at role
  rw [role]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncMeta
