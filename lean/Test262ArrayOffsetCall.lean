import Test262ArrayOffsetOrder

/-!
Array.prototype methods called through Function.prototype.call and
inherited direct methods share the same object conversion and probe
rules. The saved result is assigned and then read from global i.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

def Trial.request (q : Trial) (r : Receiver) (i : ObjectId) : Request :=
  let off := match r with
    | .position => some (.object expected)
    | _ => none
  ⟨q.method,.object i,q.operand.read r.target,off⟩

def available (h : Memory) (r : Receiver) (i : ObjectId) (m : Method) :=
  match r with
  | .position => checkedField h i (key (methodName m)) (.object (methodRef m))
  | _ =>
    checkedField h arrayCtor (key "prototype") (.object arrayProto) &&
    checkedField h arrayProto (key (methodName m)) (.object (methodRef m)) &&
    checkedField h (methodRef m) (key "call") (.object callId)

def observe (r : Receiver) (h : Memory) (v : V) : Option (V × Memory) := do
  let .saved _ := r | return (v,h)
  let t ← setValue h global savedKey v
  return (← Iteration.Indexed.read t global savedKey,t)

def execute (w : Size) (r : Receiver) (q : Trial) (base : ObjectId) (h : Memory) :
    Option Memory := do
  let (i,u) ← choose r base h q
  guard (available u r i q.method)
  let (.normal answer,a) ← ArraySearch.Gap.run w.ops u (q.request r i) | none
  let (seen,t) ← observe r a answer
  guard (!t.extra.bad && Properties.same seen (.primitive q.want))
  return t

def Executed (w : Size) (r : Receiver) (q : Trial) (base : ObjectId) (h t : Memory) :=
  ∃ i u answer a seen, choose r base h q = some (i,u) ∧ available u r i q.method = true ∧
    (ArraySearch.Gap.run w.ops u (q.request r i)).isSome = true ∧
    Replayed w.ops u (q.request r i) (.normal answer,a) ∧
    observe r a answer = some (seen,t) ∧
    (!t.extra.bad && Properties.same seen (.primitive q.want)) = true

variable {w : Size} {r : Receiver} {q : Trial} {h t : Memory} {base : ObjectId}
  {v seen : V} {aux : Option Aux}

theorem saved_read (ok : observe (.saved aux) h v = some (seen,t)) :
    Set IteratorCells.invoke h global savedKey v (.object global) h.nodes.length (.normal true,t) ∧
    Get IteratorCells.invoke t global savedKey (.object global) t.nodes.length (.normal seen,t) := by
  obtain ⟨_,put,rest⟩ := unpack ok
  obtain ⟨_,read,done⟩ := unpack rest
  cases done
  exact ⟨assigned put,Iteration.Indexed.get_data read _⟩

theorem execute_iff : execute w r q base h = some t ↔ Executed w r q base h t := by
  constructor
  · intro ok
    obtain ⟨⟨i,u⟩,chosen,rest⟩ := unpack ok
    obtain ⟨_,access,rest⟩ := unpack rest
    obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack rest
    cases status with
    | normal =>
      obtain ⟨⟨_,_⟩,read,rest⟩ := unpack rest
      obtain ⟨_,checked,last⟩ := unpack rest
      cases last
      exact ⟨_,_,_,_,_,chosen,guarded access,by rw [ran];rfl,
        ArraySearch.Gap.run_sound w.plain ran,read,guarded checked⟩
    | _ => cases rest
  · rintro ⟨i,u,answer,a,seen,chosen,access,exists_,ran,read,checked⟩
    cases hit : ArraySearch.Gap.run w.ops u (q.request r i) with
    | none => rw [hit] at exists_;cases exists_
    | some out =>
      rw [ArraySearch.Gap.agreement (ArraySearch.Gap.run_sound w.plain hit) ran] at hit
      rw [execute,chosen]
      dsimp only [Bind.bind,Option.bind]
      rw [access,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [read]
      dsimp only [Bind.bind,Option.bind]
      rw [checked];rfl

theorem measured_search (ran : Executed w r q base h t) :
    ∃ i u query start pos final result,
      choose r base h q = some (i,u) ∧
      ArraySearch.Measured w.ops u (q.request r i) query start ∧
      ArraySearch.Gap.Position query start final pos ∧
      observe r final (ArraySearch.answer q.method pos) = some (result,t) ∧
      Properties.same result (.primitive q.want) = true := by
  obtain ⟨_,_,_,_,_,chose,_,_,replayed,seen,test⟩ := ran
  obtain ⟨_,_,_,prep,_,_,atIndex,rfl⟩ := ArraySearch.Gap.accounted replayed
  exact ⟨_,_,_,_,_,_,_,chose,ArraySearch.measured_iff.mp prep,atIndex,seen,
    (Bool.and_eq_true_iff.mp test).2⟩
end JsProof.Test262.ArrayOffset
