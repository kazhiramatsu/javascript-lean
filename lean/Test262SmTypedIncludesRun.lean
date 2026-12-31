import Test262SmTypedIncludesPoison

/-!
Validate %TypedArray%.prototype.includes before numeric offset conversion. Search actual backing bytes with SameValueZero and prove the throwing length getter is bypassed for every query.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedIncludes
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

open SmTypedMethods (Method Header Rejected Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

def entry : Entry := ⟨14,.prototype,"includes",1,.validate⟩

theorem method : Method entry := ⟨rfl,rfl,rfl⟩

structure Query where
  needle : Datum
  start : Option Number
  expect : Bool
  deriving Lean.ToExpr

def Query.args (q : Query) : List V :=
  match q.start with
  | none => [.primitive q.needle]
  | some n => [.primitive q.needle,.primitive (.number n)]

def Query.call (q : Query) : TypedSearch.Call :=
  ⟨.includes,.literal q.needle,
   match q.start with | none => .absent | some n => .literal (.number n),
   .returns (.flag q.expect)⟩

def checkQuery (a : Input) (q : Query) := q.call.check false a.values

structure Evaluated (c : Ctor) (a : Input) (q : Query) : Prop where
  allocated : Ready c a
  entryPoint :
    let h := (config c.element a.values.length).store (live c.element a.values.length)
    TypedArrayBrands.call h (.object entry.id) target q.args = none ∧
    TypedArrays.validate h.slots h.load target =
      .normal (SmTypedSeries.view c.element a.values.length)
  result : ∀ le, ∃ h t, Backed c a le h t ∧
    q.call.Proved false a.values (snapshot c a le t)
  observed : ∃ answer, q.call.expected.answer = .normal answer ∧
    HarnessSelf.equal answer (flag q.expect) = true

theorem evaluated (setup : Ready c a) (ok : checkQuery a q = true) : Evaluated c a q := by
  refine ⟨setup,method.receiver _ setup.small _,fun le => ?_,flag q.expect,rfl,
    (HarnessSelf.same_iff ..).mpr rfl⟩
  obtain ⟨h,t,image,stored⟩ := setup.indexed le
  exact ⟨h,t,image,TypedSearch.Call.proved stored ok⟩

-- A read of .length would throw with an allocated error. Actual search
-- operations run over the very same heap without observing that property.
structure Immune (c : Ctor) (a : Input) (q : Query) (msg : Text) : Prop where
  descriptor : Trap
  success : Evaluated c a q
  unlikeGet : ∀ le, ∃ h t out, Backed c a le h t ∧
    TypedArrayIndex.fetch (trap msg) (snapshot c a le t) installed SmTypedShadow.slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown msg)).2) ∧
    TypedSearch.Converted q.call.start out ∧
    TypedArrays.Search.Invoked (TypedSearch.backing (snapshot c a le t) (trap msg) installed 2)
      (q.call.problem a.values out) false (.normal (flag q.expect),false)

theorem immune (ok : Evaluated c a q) (msg : Text) : Immune c a q msg := by
  refine ⟨trapped,ok,fun le => ?_⟩
  obtain ⟨h,t,back,hit⟩ := ok.result le
  obtain ⟨out,converted,exec⟩ := hit.action
  exact ⟨h,t,out,back,poison ..,converted,exec _ _ _⟩

structure Program where
  arity : Nat
  elements : List Nat
  calls : List Query
  across : Query
  last : Query
  message : Text
  deriving Lean.ToExpr

def Program.input (p : Program) : Input := .literal p.elements

def approved (p : Program) :=
  decide (p.arity = entry.arity ∧ p.calls.length = 10) && checkInput p.input &&
  p.calls.all (checkQuery p.input) && checkQuery p.input p.across && checkQuery p.input p.last

structure Checks (p : Program) : Prop where
  metadata : p.arity = entry.arity
  count : p.calls.length = 10
  data : Checked p.input
  queries : ∀ q ∈ p.calls, checkQuery p.input q = true
  across : checkQuery p.input p.across = true
  last : checkQuery p.input p.last = true

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,input_iff,Values.checked_all]
  constructor
  · rintro ⟨⟨⟨⟨⟨arity,size⟩,data⟩,calls⟩,other⟩,last⟩
    exact ⟨arity,size,data,calls,other,last⟩
  · exact fun h => ⟨⟨⟨⟨⟨h.metadata,h.count⟩,h.data⟩,h.queries⟩,h.across⟩,h.last⟩

structure Task (p : Program) (c : Ctor) : Prop where
  localMethod : Header entry c
  length : HarnessSelf.equal (num entry.arity) (num p.arity) = true
  normal : ∀ q ∈ p.calls, Evaluated c p.input q
  remoteMethod : Header entry (SmTypedWalk.peer c)
  foreign : Evaluated c p.input p.across
  invalid : Rejected entry c
  last : Immune c p.input p.last p.message

theorem task (ok : Checks p) (mem : c ∈ roster .any) : Task p c := by
  have stored := ready mem ok.data
  refine ⟨method.header c,?_,fun _ hit => evaluated stored (ok.queries _ hit),method.header _,
    evaluated stored ok.across,method.rejected mem,immune (evaluated stored ok.last) _⟩
  rw [ok.metadata]
  exact (HarnessSelf.same_iff ..).mpr rfl

def Runs (p : Program) := Checks p ∧ SmTypedShell.Complete .any (Task p) 10

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [checks_iff]
  exact ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr fun _ mem => task h mem⟩,And.left⟩

theorem each (run : Runs p) (member : c ∈ roster .any) : Task p c :=
  SmTypedShell.complete_iff.mp run.2 c member

end JsProof.Test262.SmTypedIncludes
