import Test262SmTypedReverseShell
import Test262SmTypedFindFilter
import Test262MathExactCompute

/-!
Keep the distinction between a missing fromIndex and an explicitly passed undefined. Check strict equality search over the converted view, including a genuinely rounded Math.fround or Math.f16round needle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLocate
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii)
open TypedArrays (Element)
open ByteConversions (Column)
open TypedArrayStates (target targetId)
open TypedArrayBrands (Entry)
open TypedArrayIndex (Snapshot)
open SmTypedMethods (Method Header Rejected Trap trapped installed)
open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot approve)
open SmTypedPoisonBuffer (trap)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster order)
open SmTypedData (floating selected)
open DataViews (SmallFloat History Admits Update replay)

def entry (last : Bool) : Entry :=
  if last then ⟨18,.prototype,"lastIndexOf",1,.validate⟩ else ⟨15,.prototype,"indexOf",1,.validate⟩

theorem method (last : Bool) : Method (entry last) := by
  cases last <;> exact ⟨rfl,rfl,rfl⟩

inductive Term where
  | literal (x : Number)
  | half (x : Number)
  | single (x : Number)
  deriving Lean.ToExpr

def Term.value : Term → Number
  | .literal n => n
  | .half n => MathExact.compress .half n
  | .single n => MathExact.compress .single n

inductive Evaluates : Term → Number → Prop where
  | literal : Evaluates (.literal n) n
  | half : MathExact.Computes [n] (.fround .half) result →
      MathExact.Narrowed .half n result → Evaluates (.half n) result
  | single : MathExact.Computes [n] (.fround .single) result →
      MathExact.Narrowed .single n result → Evaluates (.single n) result

theorem evaluated (t : Term) : Evaluates t t.value := by
  cases t with
  | literal => exact .literal
  | half => exact .half (.fround (MathExact.narrowed _ _)) (MathExact.narrowed _ _)
  | single => exact .single (.fround (MathExact.narrowed _ _)) (MathExact.narrowed _ _)

structure Query where
  input : Column
  search : Term
  offset : Option Datum
  answer : Number
  deriving Lean.ToExpr

def Query.arg (q : Query) : Arg := .list q.input

def Query.args (q : Query) : List V :=
  let needle := Value.primitive (.number q.search.value)
  match q.offset with
  | none => [needle]
  | some d => [needle,.primitive d]

def Query.call (q : Query) (last : Bool) : TypedSearch.Call :=
  ⟨if last then .lastIndexOf else .indexOf,.literal (.number q.search.value),
    match q.offset with | none => .absent | some d => .literal d,
    .returns (.number q.answer)⟩

def Query.test (last : Bool) (e : Element) (q : Query) :=
  (q.call last).check false (q.arg.column e)

def logical (c : Ctor) (a : Arg) (le : Bool) (pick : DataViews.Encoding) (t : History) :
    Snapshot := ⟨slot c a,le,replay pick t⟩

theorem stored (view : ReadyView c a) (setup : Born c a le s t) (valid : Admits pick t) :
    TypedSearch.Stored (logical c a le pick t) (a.column c.element) := by
  refine ⟨view.length,fun i x hit => ?_⟩
  have v := SmTypedMapped.reads setup.finalCells valid i x hit
  rw [Nat.zero_add] at v
  exact v

structure Found (last : Bool) (c : Ctor) (q : Query) : Prop where
  started : ReadyView c q.arg
  search : Evaluates q.search q.search.value
  entryPoint :
    let n := (q.arg.column c.element).length
    let h := (config c.element n).store (live c.element n)
    TypedArrayBrands.call h (.object (entry last).id) target q.args = none ∧
    TypedArrays.validate h.slots h.load target = .normal (SmTypedSeries.view c.element n)
  calls : ∀ le, ∃ s t, Born c q.arg le s t ∧ Admits Update.word t ∧
    ∀ pick, Admits pick t →
      (q.call last).Proved false (q.arg.column c.element) (logical c q.arg le pick t)
  checked : ∃ v, (q.call last).expected.answer = .normal v ∧
    HarnessSelf.equal v (.primitive (.number q.answer)) = true

theorem found (mem : c ∈ roster .any) (ready : Permitted q.arg)
    (test : Query.test last c.element q = true) : Found last c q := by
  have init := approve mem ready
  refine ⟨init,evaluated _,(method last).receiver _ (Nat.le_trans init.short (by decide)) _,
    fun le => ?_,_,rfl,(HarnessSelf.same_iff ..).mpr rfl⟩
  obtain ⟨s,t,built⟩ := init.born le
  exact ⟨s,t,built,DataViews.canonical built.finalCells.valid,fun _ valid =>
    TypedSearch.Call.proved (stored init built valid) test⟩

structure Guarded (last : Bool) (c : Ctor) (q : Query) (msg : Text) : Prop where
  descriptor : Trap
  search : Found last c q
  immune : ∀ le, ∃ s t out, Born c q.arg le s t ∧
    TypedArrayIndex.fetch (trap msg) (logical c q.arg le Update.word t) installed SmTypedShadow.slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown msg)).2) ∧
    TypedSearch.Converted (q.call last).start out ∧
    TypedArrays.Search.Invoked (TypedSearch.backing (logical c q.arg le Update.word t) (trap msg) installed 2)
      ((q.call last).problem (q.arg.column c.element) out) false
        (.normal (.primitive (.number q.answer)),false)

theorem guard_call (hit : Found last c q) (msg : Text) : Guarded last c q msg := by
  refine ⟨trapped,hit,fun le => ?_⟩
  obtain ⟨s,t,built,known,action⟩ := hit.calls le
  obtain ⟨out,converted,invoked⟩ := (action _ known).action
  refine ⟨s,t,out,built,?_,converted,invoked _ _ _⟩
  rw [TypedArrayIndex.ordinary_fetch trapped.route];rfl

end JsProof.Test262.SmTypedLocate
