import Test262SmTypedOffsetSignal
import Test262SmTypedBridgeCall
import Test262SmSuperPatternPush

/-!
Construct the one-element method array and append the other realm's function using actual Array push steps. Arrays and code heaps have separate projections. A pair of distinct identities maps the array slots to the two method origins. Each invocation preserves the caller's typed view as this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open TypedArrayIndexRealm (Site Identity)
open SmTypedBridge (callSite methodId callable)
open SmSuperPattern (Live one two Pushed pushSecond)
open SmSuperSpread (Allocated array_iff spread)
open GeneratorMeta (fn)
open FunctionNew (Store)
open Objects.Iteration

def stamp : Site → V
  | .caller => .object 10
  | .other => .object 11

def code (site : Site) := Identity.mk site methodId
def sites := [Site.caller, Site.other]

def functions := (((SmArrayTarget.start.allocate (fn 1 "sort" 1)).2).allocate (fn 1 "sort" 1)).2
def singletonList := (functions.allocate (one (stamp .caller))).2
def both := singletonList.setNode 12 (two (stamp .caller) (stamp .other))

structure Methods : Prop where
  caller : functions.node 10 = some (fn 1 "sort" 1)
  other : functions.node 11 = some (fn 1 "sort" 1)
  distinct : code .caller ≠ code .other ∧ stamp .caller ≠ stamp .other
  literal : Allocated functions [stamp .caller] 12 singletonList
  pushed : Pushed singletonList 12 1 (stamp .other) (one (stamp .caller)) both
  iteration : ∃ t, SmSuperSpread.Spread both 12 2 (sites.map stamp) t

def listOK := (spread both 12 2).any fun result => decide (result.1 = sites.map stamp)

theorem methods : Methods := by
  have actual : listOK = true := by kernel_rfl
  have built : Live singletonList 12 (one (stamp .caller)) := ⟨rfl,rfl,rfl⟩
  refine ⟨rfl,rfl,⟨(fun h => by cases h),(fun h => by cases h)⟩,array_iff.mp ?_,
    pushSecond built _,?_⟩
  · rfl
  · unfold listOK at actual
    cases observed : spread both 12 2 with
    | none => rw [observed] at actual;cases actual
    | some pair =>
      obtain ⟨xs,t⟩ := pair
      rw [observed] at actual
      have eq : xs = sites.map stamp := of_decide_eq_true actual
      cases eq
      exact ⟨t,SmSuperSpread.spread_iff.mp observed⟩

def Selected (site : Site) : Prop :=
  let h := TypedArrayFamily.projection .int32 .prototype (.named "sort")
  let object := TypedArrayFamily.address .prototype .int32
  ∀ f : Calls Unit, Get f h object (key "sort") (.object object) 2
    (.normal (.object (code site).id),h)

theorem selected (site : Site) : Selected site := by
  have installed : TypedArrayBrands.resolve .prototype "sort" = some TypedSort.method := rfl
  obtain ⟨missing,shared⟩ := TypedArrayStates.method_link installed
  exact fun _ => ⟨_,TypedArrayFamily.inherited missing shared .int32,.data⟩

structure Dispatch (site : Site) (l : Layout) (n : Nat) : Prop where
  origin : (code site).site = site
  owner : TypedArrayIndexRealm.Bound .int32
  method : Selected site
  lookup : ∀ f : Calls Unit, Get f callSite methodId (key "call") (.object methodId)
    2 (.normal (.object 2),callSite)
  preserve : ∀ invoke read,
    FunctionDispatch.run callable read invoke callSite target (.call [])
      (.object (code site).id) = invoke callSite methodId target []
  enter : TypedSort.Opens .omitted l n

theorem dispatch {l : Layout} (site : Site) (fits : l.view.Fits n) : Dispatch site l n :=
  ⟨rfl,TypedArrayIndexRealm.bound _,selected site,fun _ => Objects.get_iff.mpr rfl,
    fun _ _ => rfl,TypedSort.opens _ fits⟩

def Invocation (a : Witness) (l : Layout) (capacity n : Nat) (le : Bool)
    (site : Site) (s t : History) :=
  Dispatch site l capacity ∧ Completed (l.record (.live capacity)) n le s t ∧ Checked a le t

def Inner (a : Witness) (l : Layout) (capacity n : Nat) (le : Bool) (s u : History) :=
  ∃ t, SmTypedLoop.Loop stamp (Invocation a l capacity n le) (SmSuperSpread.start both 12)
    sites s t u

theorem interleaved {l : Layout} (fits : l.view.Fits m)
    (ok : Twice a (l.record (.live m)) n le s t u) : Inner a l m n le s u := by
  obtain ⟨_,ex⟩ := methods.iteration
  exact ⟨_,SmTypedLoop.zip ex.steps
    (.more ⟨dispatch _ fits,ok.first,ok.left⟩
      (.more ⟨dispatch _ fits,ok.second,ok.right⟩ .done))⟩

end JsProof.Test262.SmTypedOffset
