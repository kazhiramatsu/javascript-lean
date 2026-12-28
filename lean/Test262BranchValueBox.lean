import Test262BranchValueSelect

/-!
Allocate objects with ordinary Object and same-brand wrapper semantics. A fresh Boolean(false) and a fresh Number(NaN) both select the first branch without unboxing. Identity comparisons retain the actual object id.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchValue
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put realm)
open CompoundEnv (initial referenceError ctor)
open CompoundMissing (thrown unbound unbound_exact)
open ValueChoice (eval Runs eval_iff test)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

/-- A construct argument is the matching primitive of the designated
wrapper constructor, or undefined for Object() without arguments. -/
inductive Init where
  | raw (d : Datum)
  | construct (d : Datum)
  deriving Lean.ToExpr

def build (h : World) : Init → Option (V × World)
  | .raw d => some (.primitive d,h)
  | .construct d => do
    let t ← Objects.Boxing.run realm h .construct (.primitive d)
    let .normal i := t.result | none
    pure (.object i,t.heap)

inductive Made (h : World) : Init → V → World → Prop where
  | literal : Made h (.raw d) (.primitive d) h
  | newObject {tr : Objects.Boxing.Trace State}
      (boxing : Objects.Boxing.Executes realm h .construct (.primitive d) tr)
      (normal : tr.result = .normal i) : Made h (.construct d) (.object i) tr.heap

theorem build_iff {h kind v t} : build h kind = some (v,t) ↔ Made h kind v t := by
  constructor
  · intro ok
    cases kind with
    | raw d => cases ok; exact .literal
    | construct d =>
      obtain ⟨tr,ran,ok⟩ := unpack ok
      cases endResult : tr.result with
      | normal i =>
        rw [endResult] at ok
        cases ok
        exact .newObject (Objects.Boxing.run_iff.mp ran) endResult
      | typeError | throwValue _ =>
        rw [endResult] at ok
        cases ok
  · intro ok
    cases ok with
    | literal => rfl
    | newObject made normal =>
      refine repack (Objects.Boxing.run_iff.mpr made) ?_
      rw [normal]
      rfl

theorem wrap (h : World) (d : Datum) (ok : Objects.Boxing.Boxable (.primitive d)) :
    ∃ i o t, Made h (.construct d) (.object i) t ∧ Objects.Boxing.New h o i t ∧
      o.prototype = realm.wrapperPrototype (.primitive d) ∧
      t.extra.wrappers = (i,.primitive d)::h.extra.wrappers := by
  obtain ⟨o,i,t,shape,ran,fresh,saved⟩ :=
    Objects.Boxing.wrapped realm h ok (mode := .construct) trivial
  refine ⟨i,o,t,.newObject (Objects.Boxing.run_iff.mp ran) rfl,fresh,
    Objects.Lineage.boxed_prototype _ shape,?_⟩
  rw [saved]
  rfl

theorem object_new (h : World) :
    ∃ i o t, Made h (.construct .undef) (.object i) t ∧ Objects.Boxing.New h o i t ∧
      o.prototype = some ObjectBox.Brand.ordinary.prototype :=
  ⟨_,_,_,.newObject (Objects.Boxing.run_iff.mp
    (Objects.Boxing.nullish realm h (v := .undef) (.inl rfl)).2.1) rfl,
    (Objects.Boxing.allocated_new h realm.objectPrototype).1,rfl⟩

theorem constructed_truth {h d v t} (built : Made h (.construct d) v t) :
    truthy v = true := by cases built; rfl

theorem boxedTest {h d v t} (built : Made h (.construct d) v t)
    (strict : Bool) (x : String) (other : Atom) :
    let u := put t x v
    Runs (read strict) (Branch.tree ⟨.name x,.name x,other⟩) u (.normal v,u) := by
  apply (selected_iff ..).mpr
  change (value (put t x v) (.name x) >>= _) = some v
  have localHit : value (put t x v) (.name x) = some v := sameName t x v
  rw [localHit]
  change value (put t x v) (if truthy v then .name x else other) = some v
  rw [constructed_truth built]
  exact localHit

theorem object_identity (i j : ObjectId) :
    ObjectBox.strict (.object i) (.object j) = true ↔ i = j := by
  change decide (Objects.Value.object i = Objects.Value.object j) = true ↔ i = j
  rw [decide_eq_true_eq]
  exact ⟨Objects.Value.object.inj,congrArg Objects.Value.object⟩

end JsProof.Test262.BranchValue
