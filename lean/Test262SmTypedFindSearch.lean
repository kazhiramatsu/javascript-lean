import Test262SmTypedFindGate
import Test262Number

/-!
Use the shared bounded traversal for all four find methods. Strict equality, Object.is and Number.isNaN are separate callback computations. Results include the exact position or value and successful typed Get observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFind
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

open ArrayCallback (Invocation Progress Trail)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayStates (callbackId)
open SmTypedData (Admitted Constructed physical construct floats selected)

open SmTypedVisits (Executed agrees Gate Wrong gate wrong execute)
open TypedCallback (name entry)
open SmTypedData (acceptsKind kind_iff)

def method (last index : Bool) : ArrayCallback.Method :=
  match last,index with
  | false,false => .find
  | false,true => .findIndex
  | true,false => .findLast
  | true,true => .findLastIndex

theorem orderOf (last index : Bool) :
    (method last index).descending = last ∧ (method last index).folds = false ∧
    (entry (method last index)).arity = 1 := by
  cases last <;> cases index <;> exact ⟨rfl,rfl,rfl⟩

inductive Condition where
  | strict (x : Number)
  | same (x : Datum)
  | nan
  deriving Lean.ToExpr

def Condition.evaluate : Condition → Datum → Bool
  | .strict x,.number y => y.strictEqual x
  | .strict _,_ => false
  | .same x,y => Properties.same (.primitive y) (.primitive x)
  | .nan,y => NumberOps.isNaN y

theorem same_iff (x y : Datum) : (Condition.same x).evaluate y = true ↔ y = x := by
  rw [Condition.evaluate,Properties.same_iff]
  exact ⟨fun h => Value.primitive.inj h,congrArg _⟩

theorem nan_iff (y : Datum) : Condition.nan.evaluate y = true ↔ y = .number .nan :=
  NumberOps.isNaN_iff y

theorem signed_zero :
    (Condition.strict .posZero).evaluate (.number .negZero) = true ∧
    (Condition.same (.number .posZero)).evaluate (.number .negZero) = false ∧
    (Condition.strict .nan).evaluate (.number .nan) = false ∧
    Condition.nan.evaluate (.number .nan) = true := ⟨rfl,rfl,rfl,rfl⟩

def Condition.apply (p : Condition) (r : Invocation) :=
  match r.args with
  | .primitive x :: _ => flag (p.evaluate x)
  | _ => flag false

structure Trial where
  index : Bool
  predicate : Condition
  result : Datum
  deriving Lean.ToExpr

def Trial.check (last : Bool) (xs : Column) (h : Store) (q : Trial) :=
  agrees xs (method last q.index) q.predicate.apply none h (.primitive q.result)

structure Search (c : Ctor) (last : Bool) (xs : Column) (h : Store) (q : Trial) : Prop where
  gate : Gate c (method last q.index) xs.length
  direction : (method last q.index).descending = last
  trace : Executed xs (method last q.index) q.predicate.apply none h (.primitive q.result)
  observed : HarnessSelf.equal (.primitive q.result) (.primitive q.result) = true

theorem search (c : Ctor) (limit : xs.length ≤ 10)
    (tested : Trial.check last xs h q = true) : Search c last xs h q :=
  ⟨gate c _ (Nat.le_trans limit (by decide)),(orderOf ..).1,
    execute limit (orderOf ..).2.1 tested,(HarnessSelf.same_iff ..).mpr rfl⟩

-- Any visited callback corresponds to a successful Get on the same
-- receiver and a call with the actual index, value and receiver.
theorem Search.physical (run : Search c last xs h q) (stored : TypedSearch.Stored a xs)
    (call : Calls Unit) (fuel : Nat) :
    let qplan := SmTypedVisits.plan xs (method last q.index) q.predicate.apply none
    ∃ out : Trail Unit, Traversal qplan h qplan.loop.begin 0 out ∧ out.result = Objects.Completion.normal (.primitive q.result) ∧ out.heap = h ∧
      out.events.length ≤ xs.length ∧ ∀ ev ∈ out.events, ∃ x,
        TypedArrayIndex.fetch call a h (Assign.indexKey ev.index) target fuel =
          some (.normal (.primitive x),h) ∧
        ev.call = some ⟨.object callbackId,.undef,[.primitive x,num ev.index,target]⟩ ∧
        q.predicate.apply ⟨.object callbackId,.undef,[.primitive x,num ev.index,target]⟩ =
          flag (q.predicate.evaluate x) := by
  obtain ⟨out,steps,stable,answer,size,frames⟩ := run.trace.trace
  refine ⟨out,steps,answer,stable,size,fun ev hit => ?_⟩
  obtain ⟨x,_,_,args,read⟩ := (frames ev hit).element
  exact ⟨x,read _ stored _ _ _,args,rfl⟩

end JsProof.Test262.SmTypedFind
