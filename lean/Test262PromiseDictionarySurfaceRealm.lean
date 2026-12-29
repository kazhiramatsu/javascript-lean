import Test262PromiseDictionarySurfaceRead
import Test262PromiseSurfaceProbeLaw
import Test262ConstructorCalls

/-!
ES2025 §§18, 27.2.4.8 for try. Stage 3 Await Dictionary §§27.2.4.1, 27.2.4.2 supplies two separate projected built-ins in proposal profiles. Add only the method read by the source to the PromiseSurface projection. The selected method is never a constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionarySurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (World Helpers functionProto functionCtor fn)
open PromiseSurface (ctor constructorObject access)
open PromiseDictionary (Variant)

def Kind.helpers : Kind → Helpers
  | .standard | .property => .property
  | .direct => .plain
  | .construct => .ctor

def methodId : ObjectId := 19

def base (p : Program) : Object :=
  constructorObject.put (key p.label) (.data (.object methodId) true false true)

def method (p : Program) : Object := fn functionProto p.label 1

def realm (p : Program) : World :=
  let w := PromiseSurface.initial p.kind.helpers
  let (_,u) := w.fresh .builtIn (method p)
  {u with heap := u.heap.setNode ctor (base p)}

structure Ready (p : Program) : Prop where
  lookup : Get access (realm p).heap ctor (key p.label) (.object ctor) 1
    (.normal (.object methodId),(realm p).heap)
  own : (base p).own (key p.label) = some (.data (.object methodId) true false true)
  body : (realm p).heap.node methodId = some (method p)
  label : (method p).own (key "name") = some (.data (str p.label) false false true)
  length : (method p).own (key "length") = some (.data (num 1) false false true)
  callable : ((realm p).role methodId).callable = true
  noConstruct : ((realm p).role methodId).constructible = false
  function : (realm p).data functionCtor (key "prototype") = some (.object functionProto)

theorem ready (p : Program) : Ready p := by
  have own : (base p).own (key p.label) =
      some (.data (.object methodId) true false true) := Object.own_put ..
  have found : (realm p).heap.node ctor = some (base p) := rfl
  exact ⟨⟨_,.own found own,.data⟩,own,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace New
open Constructors

def entry (v : Variant) : JsProof.Test262.Properties.Method :=
  ⟨["Promise"],v.label,v.label,1⟩

def path (v : Variant) : Path := ⟨"Promise",[v.label]⟩
def attempt (v : Variant) : Attempt := ⟨none,.arrow,path v,[.object],none⟩

structure Denied (v : Variant) : Prop where
  reflection : HelperReturns (.method (entry v)) false
  test : Probe.sameValue.asserted false
  stopped : ∀ now start, EvaluateNew [entry v] now (attempt v) start .typeError (start+1)

theorem denied (v : Variant) : Denied v := by
  have bind : Binds [entry v] (path v).names (entry v) := by cases v <;> rfl
  refine ⟨helper_false _,Probe.asserts_false _,?_⟩
  intro now start
  exact .rejects .direct bind (.more .object .done) (method_not_constructor _)

end New
end JsProof.Test262.PromiseDictionarySurface
