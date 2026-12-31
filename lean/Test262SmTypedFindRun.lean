import Test262SmTypedFindFilter

/-!
Independent direct and special-number passes over the same frozen constructor roster. Retain the actual ternary branch, accessor message and complete callback results, with twenty rejected calls per constructor.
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

structure Program where
  last : Bool
  elements : List Nat
  error : Text
  arity : Nat
  first : Number
  answer : Datum
  second : Number
  guardName : Text
  yes : Datum
  no : Datum
  special : Column
  trials : List Trial
  deriving Lean.ToExpr

def Program.input (p : Program) : Input := .literal p.elements

def Program.initial (p : Program) (i : Bool) : Trial :=
  ⟨i,.strict p.first,p.answer⟩

def Program.fallback (p : Program) (i : Bool) : Trial :=
  ⟨i,.strict p.second,if ascii (name (method p.last i)) = p.guardName then p.yes else p.no⟩

def checkPair (p : Program) (i : Bool) :=
  (p.initial i).check p.last p.input.values installed &&
    (p.fallback i).check p.last p.input.values installed

def checkShell (p : Program) :=
  decide (p.arity = 1) && checkInput p.input && checkPair p false && checkPair p true

def checkSpecial (p : Program) :=
  decide (p.special.length ≤ 10 ∧ p.trials.length = 6) &&
  floats.all (fun e => acceptsKind e p.special) &&
  p.trials.all (Trial.check p.last p.special SmTypedMethods.plain)

def approved (p : Program) := checkShell p && checkSpecial p

structure Checks (p : Program) : Prop where
  length : p.arity = 1
  basic : Checked p.input
  pair : ∀ i, checkPair p i = true
  bound : p.special.length ≤ 10
  count : p.trials.length = 6
  float : ∀ e ∈ floats, Admitted e p.special
  tests : ∀ q ∈ p.trials, q.check p.last p.special SmTypedMethods.plain = true

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,checkShell,checkSpecial,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,input_iff,decide_eq_true_eq,
    Values.checked_all,Values.checked_all]
  constructor
  · rintro ⟨⟨⟨⟨n,plain⟩,left⟩,right⟩,⟨⟨small,k⟩,vals⟩,tested⟩
    exact ⟨n,plain,(fun i => by cases i;exact left;exact right),small,k,
      fun _ hit => kind_iff.mp (vals _ hit),tested⟩
  · intro yes
    exact ⟨⟨⟨⟨yes.length,yes.basic⟩,yes.pair false⟩,yes.pair true⟩,
      ⟨⟨yes.bound,yes.count⟩,fun _ hit => kind_iff.mpr (yes.float _ hit)⟩,yes.tests⟩

structure Pair (p : Program) (c : Ctor) (i : Bool) : Prop where
  created : Ready c p.input
  accessor : Trap
  error : ∀ le t, TypedArrayIndex.fetch (trap p.error) (snapshot c p.input le t) installed
    SmTypedShadow.slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown p.error)).2)
  arity : HarnessSelf.equal (num (entry (method p.last i)).arity) (num p.arity) = true
  start : Search c p.last p.input.values installed (p.initial i)
  again : Search c p.last p.input.values installed (p.fallback i)
  invalid : Wrong c (method p.last i) p.input.values.length

theorem pair (ok : Checks p) (mem : c ∈ roster .any) (i : Bool) : Pair p c i := by
  have bound : p.input.values.length ≤ 10 := by rw [Input.length];exact ok.basic.size
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (ok.pair i)
  have prior := search c bound x
  refine ⟨ready mem ok.basic,trapped,fun _ _ => poison ..,?_,prior,search c bound y,wrong prior.gate⟩
  rw [(orderOf ..).2.2,ok.length]
  exact (HarnessSelf.same_iff ..).mpr rfl

structure Floats (p : Program) (c : Ctor) : Prop where
  constructed : Constructed c p.special
  queries : ∀ q ∈ p.trials, Search c p.last p.special SmTypedMethods.plain q

theorem float (ok : Checks p) (mem : c ∈ selected) : Floats p c := by
  obtain ⟨member,selected⟩ := SmTypedData.selected_mem mem
  exact ⟨construct member (ok.float _ selected),fun _ hit => search c ok.bound (ok.tests _ hit)⟩

def names (p : Program) : List V :=
  [GeneratorMeta.str (name (method p.last false)),GeneratorMeta.str (name (method p.last true))]

structure Runs (p : Program) : Prop where
  checks : Checks p
  frozen : Objects.Integrity.Holds .frozen (SmTypedShell.frozen .any)
  names : SmTypedFilter.ForEach (names p)
  first : SmTypedFilter.Ordered (roster .any) (fun c => ∀ i, Pair p c i)
  errors : ∃ t, SmTypedLoop.Visits (SmTypedShell.Visit (fun c => ∀ i, Pair p c i) 20)
    (roster .any) HarnessSelf.initial t
  second : SmTypedFilter.Selection (Floats p)

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [checks_iff]
  constructor
  · intro ok
    have complete := fun c mem i => pair (c:=c) ok mem i
    exact ⟨ok,SmTypedShell.readonly _,SmTypedFilter.ordered _ (by change 2 ≤ Arrays.maxLength;decide),
      ⟨SmTypedFilter.ordered _ (by decide),complete⟩,
      SmTypedShell.visit_all complete 20 SmIntrinsicError.initial,
      SmTypedFilter.select fun _ hit => float ok hit⟩
  · exact Runs.checks

end JsProof.Test262.SmTypedFind
