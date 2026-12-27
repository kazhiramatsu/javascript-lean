import ObjectArguments
import ObjectErrorText
import Test262StringTrimTerms
import Test262ArgumentsState
import Test262StringOverride

/-! Fresh original receivers for borrowed trim. A zero-parameter
function returns its arguments object. Strict and sloppy callee
descriptors differ. The well-known iterator identity is distinct from
the one used by Object.prototype.toString for @@toStringTag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes
open Objects
open Values (Text Datum)
open StringScripts (World proto getter)
open PrimitiveHome (key)
open BoxedBrand (link)

def message (s : Text) := Descriptor.data (.primitive (.text s)) true false true

def errorPrototype := proto 0 [(key "constructor",link 39),(Conversion.toStringKey,link 41),
  (ErrorText.nameKey,message ErrorText.defaultName),(ErrorText.messageKey,message [])]

def initial : World :=
  let root := proto 0 [(key "String",link 35),(key "Error",link 39)]
  let ctor := proto 34 [(key "prototype",.data (.object 40) false false false)]
  let h := StringTrim.initial.setNode 36 root
  {h with nodes := h.nodes ++ [ctor,errorPrototype,proto 34,proto 34,proto 34]}

theorem error_links :
    Get getter initial 36 (key "Error") (.object 36) 3 (.normal (.object 39),initial) ∧
    Get getter initial 39 (key "prototype") (.object 39) 3 (.normal (.object 40),initial) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

def error : Option Text → Object
  | none => proto 40
  | some s => proto 40 [(ErrorText.messageKey,message s)]

def iteratorKey := Key.symbol Symbols.Constant.iterator.id

def args (strict : Bool) (f : ObjectId) (xs : List Datum) :=
  let visible := Objects.Arguments.visible 0 (xs.map Objects.Value.primitive)
  let method := if strict then 42 else f
  let o := visible.put ArgumentScripts.calleeKey (ArgumentScripts.calleeDescriptor strict method)
  o.put iteratorKey (link 43)

theorem methods (strict : Bool) (f : ObjectId) (xs : List Datum) :
    (args strict f xs).own iteratorKey = some (link 43) ∧
    (args strict f xs).own ArgumentScripts.calleeKey =
      some (ArgumentScripts.calleeDescriptor strict (if strict then 42 else f)) ∧
    iteratorKey ≠ Tagging.tagKey ∧
    ArgumentScripts.aliases 0 [] (xs.map Objects.Value.primitive) = [] := by
  unfold args
  have ne : ArgumentScripts.calleeKey ≠ iteratorKey := by intro eq;cases eq
  rw [Object.own_put_other _ ne _]
  exact ⟨Object.own_put ..,Object.own_put ..,(by intro eq;cases eq),rfl⟩

inductive Source where
  | error (contents : Option Text)
  | args (actuals : List Datum)
  deriving Lean.ToExpr

def Source.arguments : Source → Bool
  | .args _ => true
  | .error _ => false

def build (strict : Bool) : Source → ObjectId × World
  | .error m => initial.allocate (error m)
  | .args xs =>
    let (fn,_,h) := StringOverride.declare initial
    h.allocate (args strict fn xs)

inductive Built (strict : Bool) : Source → ObjectId → World → Prop where
  | error : Get getter initial 36 (key "Error") (.object 36) 3 (.normal (.object 39),initial) →
      Get getter initial 39 (key "prototype") (.object 39) 3 (.normal (.object 40),initial) →
      initial.allocate (error m) = (i,t) → initial.node i = none → t.node i = some (error m) →
      Built strict (.error m) i t
  | args : StringOverride.Declared initial fn p h →
      h.allocate (args strict fn xs) = (i,t) → h.node i = none → t.node i = some (args strict fn xs) →
      Built strict (.args xs) i t

theorem built (ok : build strict source = (i,t)) : Built strict source i t := by
  cases source with
  | error m =>
    cases ok
    exact .error error_links.1 error_links.2 rfl (Heap.allocate_fresh _ (error m)) (Heap.node_allocate ..)
  | args xs =>
    let d := StringOverride.declare initial
    have fn := StringOverride.declared
      (show StringOverride.declare initial = (d.1,d.2.1,d.2.2) from rfl)
    cases ok
    exact .args fn rfl (Heap.allocate_fresh _ (args strict d.1 xs)) (Heap.node_allocate ..)

end JsProof.Test262.StringTrimTypes
