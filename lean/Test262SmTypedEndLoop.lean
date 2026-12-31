import Test262SmTypedEndObserved

/-!
The outer loop iterates native constructors and the inner loop destructures every realm combination. Each combination records two fresh distinct exceptions in the common harness heap. The eight caught failures per constructor compose into a single chain of eighty allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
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
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open SmTypedLoop (Visits)
open SmClassReject (Caught)
open TryCatch (World)

def Entered (p : Program) (c : Ctor) (r : Route) (h t : World) :=
  Exercise p c r ∧ Caught 2 h t ∧
  ∀ le, ∃ b, Scenario c.element p.x p.y le b ∧ Observed p ⟨view c.element 2,le,b⟩

def Outer (p : Program) (c : Ctor) (h t : World) :=
  Receiver c ∧ SmTypedLoop.Completed Route.value (Entered p c) routes h t

def Runs (p : Program) := Checks p ∧
  ∃ t, SmTypedShell.Loop .native (Outer p) HarnessSelf.initial t ∧
    t.nodes.length = HarnessSelf.initial.nodes.length + 80

theorem two (caught : Caught (n+2) h t) : ∃ u, Caught 2 h u ∧ Caught n u t := by
  cases caught with
  | more a tail =>
    cases tail with
    | more b rest => exact ⟨_,.more a (.more b .done),rest⟩

theorem enter (ok : Checks p) (member : c ∈ roster .native)
    (caught : Caught (xs.length*2) h t) :
    Visits (Entered p c) xs h t := by
  induction xs generalizing h with
  | nil => cases caught;exact .done
  | cons r rs ih =>
    rw [List.length_cons,Nat.succ_mul] at caught
    obtain ⟨u,errors,rest⟩ := two caught
    have ex := exercise ok member r
    refine .more ⟨ex,errors,?_⟩ (ih rest)
    intro le
    obtain ⟨b,run⟩ := ex.memory le
    exact ⟨b,run,feedback ok run⟩

theorem executed (ok : Checks p) : Runs p := by
  let f : Ctor → Prop := fun c => c ∈ roster .native
  obtain ⟨t,visits⟩ := SmTypedShell.visit_all (f:=f) (xs:=roster .native)
    (fun _ hit => hit) 8 SmIntrinsicError.initial
  refine ⟨ok,t,SmTypedShell.loop_iff.mpr ?_,SmTypedShell.count
    (SmTypedShell.loop_iff.mpr visits)⟩
  generalize roster .native = xs at visits ⊢
  generalize HarnessSelf.initial = h at visits ⊢
  induction visits with
  | done => exact .done
  | more step _ ih =>
    exact .more ⟨receiver _,SmTypedLoop.completed_iff.mpr
      ⟨literal,enter ok step.2.1 step.2.2⟩⟩ ih

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun h => executed (checks_iff.mp h),fun h => checks_iff.mpr h.1⟩

theorem each (run : Runs p) (member : c ∈ roster .native) (a b : Bool) :
    ∃ h t, Entered p c ⟨a,b⟩ h t := by
  obtain ⟨_,_,loop,_⟩ := run
  obtain ⟨_,_,_,inner⟩ := loop.each member
  have steps := (SmTypedLoop.completed_iff.mp inner).2
  clear inner
  have hit := all_routes a b
  generalize routes = xs at steps hit
  induction steps with
  | done => cases hit
  | more first _ ih =>
    rcases List.mem_cons.mp hit with rfl|next
    · exact ⟨_,_,first⟩
    · exact ih next

end JsProof.Test262.SmTypedEnd
