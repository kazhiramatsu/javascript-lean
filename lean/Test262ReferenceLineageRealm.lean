import Test262ReferenceFieldsState
import ObjectHasInstance
import ObjectIntegrityOrdinary

/-!
An ordinary realm projection for prototype and brand checks. Identity 13 is the inherited Function.prototype[Symbol.hasInstance]. The two independent choices of ordinary strictness and presence of the normative optional legacy accessor are both checked. Only observed constructor and prototype data is projected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceLineage
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)


inductive Brand where
  | object | function | number | array | string
  deriving Lean.ToExpr, DecidableEq

def Brand.id : Brand → ObjectId
  | .object => 2
  | .function => 10
  | .number => 4
  | .array => 6
  | .string => 8

def Brand.label : Brand → String
  | .object => "Object"
  | .function => "Function"
  | .number => "Number"
  | .array => "Array"
  | .string => "String"

def Brand.prototype : Brand → ObjectId
  | .object => 1
  | .function => 3
  | .number => 5
  | .array => 7
  | .string => 9

def proto (id : ObjectId) : Object :=
  {ordinary with properties := [hidden "constructor" (.object id) true]}

def root (legacy : Bool) : Object :=
  let base := ReferenceDelete.objectProto.put (key "isPrototypeOf")
    (.data (.object 12) true false true)
  if legacy then base.put Prototypes.legacyKey (.accessor (some 14) (some 15) false true)
  else base

def globalObject : Object :=
  {global with properties := global.properties ++ [
    hidden "Number" (.object 4) true, hidden "Array" (.object 6) true,
    hidden "String" (.object 8) true, hidden "Function" (.object 10) true,
    hidden "Math" (.object 11) true, hidden "TypeError" (.object 18) true]}

def baseObject := fn 3 "Object" 1 [link 1 false,hidden "getPrototypeOf" (.object 16) true,
    hidden "preventExtensions" (.object 17) true]

def hasInstanceKey := Key.symbol 0

def functionProto := fn 1 "" 0 [hidden "constructor" (.object 10) true,
    (hasInstanceKey,.data (.object 13) false false false)]

def initial (legacy : Bool) (names : List String := []) : World :=
  ⟨[VariableHoist.populate false globalObject (names.map key),root legacy,baseObject,
    functionProto,fn 3 "Number" 1 [link 5 false],proto 4,
    fn 3 "Array" 1 [link 7 false],proto 6,
    fn 3 "String" 1 [link 9 false],proto 8,
    fn 3 "Function" 1 [link 3 false],ordinary,
    fn 3 "isPrototypeOf" 1,fn 3 "[Symbol.hasInstance]" 1,
    fn 3 "get __proto__" 0,fn 3 "set __proto__" 1,fn 3 "getPrototypeOf" 1,
    fn 3 "preventExtensions" 1,fn 3 "TypeError" 1 [link 19 false],proto 18],()⟩

def box : Boxing.Realm Unit := ⟨1,fun _ => none,fun s _ _ => s⟩

def instanceOps : HasInstance.Ops Unit where
  callable _ i := [2,4,6,8,10].contains i
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get hooks h i (key "prototype") (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def instanceOf (strict : Bool) (h : World) (x : ObjectId) (b : Brand) :
    Option (Bool × World) := do
  let (.object id,u) ← read b.label strict h | none
  guard (id = b.id)
  let (.object 13,t) ← get u id hasInstanceKey | none
  let (.normal result,w) ← HasInstance.run instanceOps t (.object id) (.object x) | none
  pure (result,w)

def query (h : World) (receiver x : ObjectId) : Option (Bool × World) := do
  let (.object 12,t) ← get h receiver (key "isPrototypeOf") | none
  let (.normal result,w) ← Lineage.isPrototypeOf box t (.object receiver) (.object x) | none
  pure (result,w)

def empty : Assignment.Env.Right Unit := fun h _ =>
  let (i,t) := h.allocate ordinary
  some (.normal (.object i),t)

def constructor (strict : Bool) (name : String) (id : ObjectId) :
    Assignment.Env.Right Unit := fun h _ => do
  let (.object c,t) ← read name strict h | none
  guard (c = id)
  FunctionNew.Base.construct hooks ReferenceFields.empty 1 c t.nodes.length t

def method (strict : Bool) (name : String) (id : ObjectId) (h : World) : Option World := do
  let (.object 2,h) ← read "Object" strict h | none
  let (.object i,t) ← get h 2 (key name) | none
  guard (i = id)
  pure t

theorem lookup_own (legacy strict b) :
    read (Brand.label b) strict (initial legacy) =
      some (.object b.id,initial legacy) ∧
    get (initial legacy) b.id (key "prototype") =
      some (.object b.prototype,initial legacy) ∧
    get (initial legacy) b.id hasInstanceKey = some (.object 13,initial legacy) := by
  cases b <;> cases strict <;> cases legacy <;> exact ⟨rfl,rfl,rfl⟩

theorem queried {h i j b} (method : get h i (key "isPrototypeOf") = some (.object 12,h))
    (path : Lineage.contains h j i = some b) :
    query h i j = some (b,h) ∧ (b = true ↔ Reach h j i) :=
  ⟨repack method (repack (Lineage.object_test box path).1 rfl),(Lineage.object_test box path).2⟩

end JsProof.Test262.ReferenceLineage
