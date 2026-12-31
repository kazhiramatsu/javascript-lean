import Test262SmTypedWalkReject
import Test262SmTypedWalkMethod
import Test262SmTypedShadowHeap
import Test262SmTypedGetter
import Test262TypedSearchConvert

/-!
Methods in the validation family inherit the same brand gate. Model the call receiver explicitly. The live proxy carries no typed slots, while the underlying typed view has them. A missing slot prevents entry regardless of argument values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedMethods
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
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open TypedArrayBrands (method_flags method_node)
open TypedArrayFamily (projection address)
open SmTypedWalk (links proxyId handlerId store candidates callbackSurface)
open ArrayCallback.Dense (request buffer ops events)

structure Method (m : Entry) : Prop where
  table : resolve .prototype m.key = some m
  validates : m.route = .validate
  name : m.method.name = m.key

def members (m : Entry) (e : Element) :=
  let h := projection e .prototype (.named m.key)
  let i := address .prototype e
  ∀ call : Calls Unit, Get call h i (key m.key) (.object i) 2 (.normal (.object m.id),h)

def surface (m : Entry) : Store :=
  ⟨[{},fn 0 "" 0 [hidden "call" (.object 3) true],fn 1 m.method.name m.arity,fn 1 "call" 1],()⟩

structure Header (m : Entry) (c : Ctor) : Prop where
  binds : SmTypedShell.Bound c
  native : TypedArrayIndexRealm.Bound c.element
  found : members m c.element
  metadata : (surface m).node 2 = some (fn 1 m.key m.arity)
  length : ∀ call : Calls Unit, Get call (surface m) 2 Assign.lengthKey (.object 2) 1
    (.normal (num m.arity),surface m)
  dispatch : ∀ call : Calls Unit, Get call (surface m) 2 (key "call") (.object 2) 2
    (.normal (.object 3),surface m)
  callable : ∀ h, TypedArrayBrands.Store.callable h (.object m.id) = true

theorem Method.header (ok : Method m) (c : Ctor) : Header m c := by
  obtain ⟨miss,hit⟩ := TypedArrayStates.method_link ok.table
  refine ⟨SmTypedShell.bound _,TypedArrayIndexRealm.bound _,?_,?_,?_,?_,
    fun _ => (method_flags _ ok.table).1⟩
  · exact TypedArrayFamily.method_read miss hit _
  · rw [← ok.name];rfl
  · intro call; exact get_iff.mpr rfl
  · intro call; exact get_iff.mpr rfl

theorem Method.dispatch (ok : Method m) (h : TypedArrayBrands.Store) (v : V) (args : List V) :
    TypedArrayBrands.call h (.object m.id) v args = TypedArrayBrands.enter h v args .validate := by
  rw [TypedArrayBrands.call,(method_flags h ok.table).1]
  dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
  rw [method_node h ok.table,← ok.validates]
  rfl

theorem Method.receiver (ok : Method m) (e : Element) (small : n ≤ 4096) (args : List V) :
    let h := (config e n).store (live e n)
    TypedArrayBrands.call h (.object m.id) target args = none ∧
    TypedArrays.validate h.slots h.load target = .normal (SmTypedSeries.view e n) := by
  have valid := (SmTypedSet.built e small).made.validated
  exact ⟨(ok.dispatch ..).trans (TypedArrayBrands.valid_receiver valid),valid⟩

theorem Method.reject (ok : Method m) {h : TypedArrayBrands.Store} {v : V}
    (missing : TypedArrays.read h.slots v = none) (args : List V) :
    TypedArrayBrands.call h (.object m.id) v args = some (.fail .slot) :=
  (ok.dispatch ..).trans (TypedArrayBrands.slot_first missing).2.1

def denies (m : Entry) (e : Element) (v : V) := decide
  (TypedArrayBrands.call (store e) (.object m.id) v [] = some (.fail .slot))

theorem missing (e : Element) (mem : v ∈ candidates) : TypedArrays.read (store e).slots v = none :=
  (Values.checked_all (fun x => decide (TypedArrays.read (store e).slots x = none))
    candidates).mp rfl v mem |> of_decide_eq_true

structure Rejected (m : Entry) (c : Ctor) : Prop where
  constructor : Created c (.direct 0)
  proxy : links proxyId = .live targetId handlerId
  targetSlot : (store c.element).slots targetId = some (config c.element 0).view
  noForward : (store c.element).slots proxyId = none
  targetValid : TypedArrayBrands.call (store c.element) (.object m.id) target [] = none
  rejected : ∀ v ∈ candidates, ∀ args, TypedArrayBrands.call (store c.element) (.object m.id) v args =
    some (.fail .slot)
  loop : ArrayCallback.Executes (ops deny 2 (denies m c.element)) callbackSurface (request 1 2)
    ⟨.normal .undef,callbackSurface,events 1 2 0 candidates⟩

theorem Method.rejected (ok : Method m) (mem : c ∈ roster .any) : Rejected m c := by
  have falsified := SmTypedWalk.rejected mem .value
  have pass : candidates.all (denies m c.element) = true :=
    (Values.checked_all ..).mpr fun v hit => decide_eq_true (ok.reject (missing _ hit) [])
  refine ⟨falsified.constructor,rfl,rfl,rfl,?_,fun v hit => ok.reject (missing _ hit),
    ArrayCallback.Dense.executes deny 2
      (show callbackSurface.node 1 = some (buffer (some 0) candidates) by rfl) (by decide) pass⟩
  rw [ok.dispatch]
  exact falsified.targetEnters

end JsProof.Test262.SmTypedMethods
