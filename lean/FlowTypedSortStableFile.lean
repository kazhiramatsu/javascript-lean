import FlowTypedSortStableCall
import FlowTypedSortStableReverse

/-! For each admitted element type and mutable factory the same
array supplies a presorted call, the reverse, and a second sort.
Both readbacks compare to the exact columns from the source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStableComposition
open Flow.Linear (Code effect machine fetch sequence require)
open Flow (Runs)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSortStable
open TypedSortStable.SourceArray (ascending descending)
open DataViewFlow (Trace)
variable {n : Nat} {xs ys : List Nat} {e : Element} {f : Factory} {le : Bool}

open TypedTransferPlans (Direct direct_iff)
open TypedArrayFactoryComposition (followed)
open TypedAnswerComposition (each_iff)
variable {p : TypedSortStable.Program} {flags : Features} {half : Bool}

def gates (n : Nat) (f : Factory) (e : Element) : Code Unit Unit :=
  (gate (ascending n) e f).bind fun _ => gate (descending n) e f

def Details (n : Nat) (out : List Nat) (le : Bool) (f : Factory) (e : Element) :=
  Checks (ascending n) (ascending n) e f le ∧
  Trace (exchange ((ascending n).length+1) (ascending n)) () (descending n) () ∧
  Checks (descending n) out e f le

theorem both_iff :
    (Trace (gates n f e) () () () ∧ Details n ys le f e) ↔ Both n ys e f le := by
  rw [gates,followed,Details,exchange_iff]
  constructor
  · rintro ⟨⟨a,b⟩,presorted,edited,shuffled⟩
    exact ⟨invocation_iff.mp ⟨a,presorted⟩,edited,invocation_iff.mp ⟨b,shuffled⟩⟩
  · intro ok
    obtain ⟨a,presorted⟩ := invocation_iff.mpr ok.presorted
    obtain ⟨b,shuffled⟩ := invocation_iff.mpr ok.shuffled
    exact ⟨⟨a,b⟩,presorted,ok.edited,shuffled⟩

def Table (n : Nat) (ys : List Nat) (flags : Features) (half le : Bool) :=
  Direct (gates n) (Details n ys le)
    (Family.numeric.elements half) (TypedCtorNew.options true flags)

theorem table_iff : Table n ys flags half le ↔
    TypedSpan.Every (fun f => Visits (fun e => Both n ys e f le)
      (Family.numeric.elements half)) (TypedCtorNew.options true flags) :=
  (direct_iff (fun _ _ => both_iff)).trans each_iff.symm

def Checked (p : TypedSortStable.Program) :=
  Source p.size ∧ ∀ flags : Features, flags.immutable = false →
    ∀ half le, Table p.size p.expected flags half le

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ⟨src,all⟩ => ⟨generated_iff.mp src,fun f h a b => table_iff.mp (all f h a b)⟩,
    fun p => ⟨generated_iff.mpr p.initial,fun f h a b => table_iff.mpr (p.all f h a b)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSortStable.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSortStable.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSortStableComposition
