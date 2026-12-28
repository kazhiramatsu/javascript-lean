import Test262ReferenceLineageRealm

/-!
OrdinaryHasInstance reads the inherited symbol method and follows the actual prototype chain. Constructor probes observe the inherited constructor on Object and Number instances. No internal numeric payload of the wrapper can be observed in this projection. Math is an ordinary noncallable namespace object.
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


def brands := [Brand.object,.function,.string,.number,.array]

def inspect (strict : Bool) (b : Brand) (h : World) : Option (Bool × World) := do
  let (.object i,t) ← read "__obj" strict h | none
  instanceOf strict t i b

def inspectAll (strict : Bool) : List Brand → World → Option (List Bool × World)
  | [],h => some ([],h)
  | b::bs,h => do
    let (status,t) ← inspect strict b h
    let (other,u) ← inspectAll strict bs t
    pure (status::other,u)

def instances (strict legacy : Bool) : Option (List Bool × World) := do
  let h ← put "__obj" empty (initial legacy ["__obj"]) strict
  inspectAll strict brands h

def objectHeap (legacy : Bool) :=
  (((initial legacy).setNode 0 (globalObject.put (key "__obj") (cell (.object 20)))).allocate
    ordinary).2

theorem ordinaryInstance (strict legacy : Bool) (b : Brand) :
    let h := objectHeap legacy
    inspect strict b h = some (decide (b = .object),h) ∧
    HasInstance.ResultOf instanceOps h (.object b.id) (.object 20)
      (.normal (decide (b = .object)),h) ∧
    (Reach h 20 b.prototype ↔ b = .object) := by
  dsimp only
  have through : Lineage.contains (objectHeap legacy) 20 b.prototype =
      some (decide (b = .object)) := by cases b <;> cases legacy <;> rfl
  refine ⟨?_,HasInstance.run_iff.mp ?_,(Lineage.contains_iff through).symm.trans
    (decide_eq_true_iff)⟩
  · cases b <;> cases strict <;> cases legacy <;> rfl
  · cases b <;> cases legacy <;> rfl

theorem measured (strict legacy : Bool) (bs : List Brand) :
    inspectAll strict bs (objectHeap legacy) =
      some (bs.map (fun b => decide (b = .object)),objectHeap legacy) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact repack (ordinaryInstance strict legacy b).1 (repack ih rfl)

theorem membership (strict legacy) : instances strict legacy =
    some ([true,false,false,false,false],objectHeap legacy) := by
  have init : put "__obj" empty (initial legacy ["__obj"]) strict = some (objectHeap legacy) :=
    by cases strict <;> cases legacy <;> rfl
  exact repack init (measured strict legacy brands)

def checkCtor (strict : Bool) (x : String) (brand : Brand) (h : World) : Option World := do
  let h ← put x (constructor strict brand.label brand.id) h strict
  let (.object i,t) ← read x strict h | none
  let (v,u) ← get t i (key "constructor")
  let (expected,w) ← read brand.label strict u
  guard (GeneratorMeta.strict v expected)
  pure w

def constructors (strict legacy : Bool) : Option World := do
  let h ← checkCtor strict "objInstance" .object
    (initial legacy ["objInstance","numInstance"])
  checkCtor strict "numInstance" .number h

def ctorHeap (legacy : Bool) :=
  let g := (globalObject.put (key "objInstance") (cell (.object 20))).put
    (key "numInstance") (cell (.object 21))
  let h := ((initial legacy).setNode 0 g).allocate ordinary
  (h.2.allocate {prototype := some 5}).2

theorem matching (strict legacy) :
    let h := ctorHeap legacy
    constructors strict legacy = some h ∧
    Objects.Search h 20 (key "constructor") h.nodes.length
      (some ⟨1,.data (.object 2) true false true⟩) ∧
    Objects.Search h 21 (key "constructor") h.nodes.length
      (some ⟨5,.data (.object 4) true false true⟩) :=
  by cases strict <;> cases legacy <;> exact ⟨rfl,Objects.search_iff.mpr rfl,Objects.search_iff.mpr rfl⟩

def newMath (strict : Bool) (h : World) : Option (Outcome Unit V) := do
  let (.object 11,t) ← read "Math" strict h | none
  guard (t.node 11 = some ordinary)
  if instanceOps.callable t 11 then none else pure (.typeError,t)

def math (strict legacy : Bool) : Option World := do
  let (.object requested,h) ← read "TypeError" strict (initial legacy) | none
  let (.typeError,t) ← newMath strict h | none
  let (i,t) := t.allocate {prototype := some 19}
  let (ctor,u) ← get t i (key "constructor")
  guard (ctor = .object requested)
  pure u

def errorHeap (legacy : Bool) :=
  ((initial legacy).allocate {prototype := some 19}).2

theorem rejects_math (strict legacy) :
    instanceOps.callable (initial legacy) 11 = false ∧
    newMath strict (initial legacy) = some (.typeError,initial legacy) ∧
    math strict legacy = some (errorHeap legacy) :=
  by cases strict <;> cases legacy <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ReferenceLineage
