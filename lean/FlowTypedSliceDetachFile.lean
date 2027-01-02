import FlowTypedSliceDetachEmpty

/-! Paired zero-count calls preserve the shared holder and carry
the saved counter from the first invocation into the second one. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetachComposition
open TypedSliceDetach
open TypedSpecies (initial resultId sourceBuffer outputBuffer)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Span Transfer)
open Objects.TypedArrays.Species (Arguments)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {a b : Task} {e : Element} {f : Factory} {h t : History}
open TypedWindowComposition (find)
open TypedTransferPlans (Direct direct_iff)
open TypedArrayFactoryComposition (followed)
open TypedArraySetup (factories)
variable {p : TypedSliceDetach.Program} {before after : Nat} {again : Bool}

def Twice (a b : Task) (e : Element) (f : Factory) (before after : Nat) (again : Bool) :=
  Setup a e f ∧ EmptyResult a e f ∧ (finalHeap a e).extra.counter = before ∧
    (entry b).extra.counter = (finalHeap a e).extra.counter ∧
    (entry b).node 3 = (finalHeap a e).node 3 ∧ Setup b e f ∧ EmptyResult b e f ∧
    (again = true → (result b e f).view.element = e) ∧ (finalHeap b e).extra.counter = after

def findTwice (e : Element) := (find e .slice).bind fun _ => find e .slice

theorem twice_iff :
    (Trace (findTwice e) () () () ∧ Twice a b e f before after again) ↔
      Pair a b e f before after again := by
  rw [findTwice,followed]
  constructor
  · rintro ⟨⟨one,two⟩,first,seen,count,carry,node,second,seen',kind,last⟩
    exact ⟨setup_iff.mp ⟨one,first⟩,empty_iff.mp seen,count,carry,node,
      setup_iff.mp ⟨two,second⟩,empty_iff.mp seen',kind,last⟩
  · intro ok
    obtain ⟨one,first⟩ := setup_iff.mpr ok.prior
    obtain ⟨two,second⟩ := setup_iff.mpr ok.later
    exact ⟨⟨one,two⟩,first,empty_iff.mpr ok.seen,ok.number,ok.counter,ok.shared,second,
      empty_iff.mpr ok.resultOK,ok.original,ok.numberOK⟩

def select (p : TypedSliceDetach.Program) (e : Element) :=
  match p.pair with
  | none => find e .slice
  | some _ => findTwice e

def Conditions (p : TypedSliceDetach.Program) (e : Element) (f : Factory) :=
  match p.pair with
  | none => Failure ⟨.positive,p.hook⟩ e f p.finalCount
  | some (n,again) => Twice ⟨.empty,p.hook⟩ ⟨.cancel,p.hook⟩ e f n p.finalCount again

theorem scenario_iff :
    (Trace (select p e) () () () ∧ Conditions p e f) ↔ ScenarioOK p e f := by
  unfold select Conditions ScenarioOK
  cases p.pair with
  | none => exact failure_iff
  | some row => cases row; exact twice_iff

def Checked (p : TypedSliceDetach.Program) :=
  ∀ flags half, Direct (fun _ => select p) (fun f e => Conditions p e f)
    (p.family.elements half) (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  apply forall_congr'
  intro flags
  apply forall_congr'
  intro half
  rw [direct_iff (ok:=fun f e => ScenarioOK p e f) (fun _ _ => scenario_iff)]
  exact (TypedTransferPlans.each (all:=TypedSpan.Every _) True.intro
    (fun _ _ => Iff.rfl) _).symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSliceDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSliceDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSliceDetachComposition
