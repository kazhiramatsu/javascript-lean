import Test262SmTypedForeignRead
import Test262SmSuperPatternPush
import Test262TypedArrayIndexRealmName

/-!
The foreign Script produces two distinct Int32 views, one over a new ordinary buffer and one over a SharedArrayBuffer, without any concurrent agent. Model both the one-element array literal and the subsequent Array.prototype.push.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedForeign
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmTypedClone (Shape Each)
open TypedCtorNew (Source Made)
open TypedArrayIndexRealm (Identity)
open SmSuperPattern (one two pushSecond)
open SmSuperSpread (Allocated Spread)
open SmTypedLoop (Visits)

def Kind.source : Kind → Source
  | .direct => .count 0
  | .shared => .buffer ⟨true,.bytes 0⟩

def foreign (k : Kind) := (k.source.sample .int32).record .int32 .passthrough

theorem initialized (k : Kind) (le : Bool) :
    ∃ mem, Made k.source .int32 .passthrough le mem := by
  have good : k.source.valid .int32 = true := by cases k <;> rfl
  exact TypedCtorNew.made (flags:=⟨false,false,false⟩) good
    (fun _ => rfl) (by cases k <;> exact .head _) le

theorem origin (k : Kind) :
    k.source.shared = decide (k = .shared) ∧ (foreign k).length = some 0 ∧
    (foreign k).byteLength = 0 := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

theorem copied {c : Ctor} (k : Kind) (hit : c ∈ roster .native) :
    Shape (foreign k) c.element 0 := by
  have numeric := (SmTypedClone.numeric hit).2
  refine SmTypedClone.shape (origin k).2.1 ?_ ?_ ?_
  · rw [numeric]; cases k <;> rfl
  · cases k <;> decide
  · cases k <;> decide

theorem cross (k : Kind) {c : Ctor} (hit : c ∈ roster .native) :
    TypedArrayIndexRealm.ctor .other .int32 ≠ TypedArrayIndexRealm.ctor .caller c.element ∧
    Identity.mk .other (foreign k).view.buffer ≠ Identity.mk .caller (destination+1) ∧
    Shape (foreign k) c.element 0 :=
  ⟨(fun eq => by cases eq),(fun eq => by cases eq),copied k hit⟩

def Kind.ref : Kind → V
  | .direct => .object 10
  | .shared => .object 12

-- Each post-eval value enters the outer array as an opaque foreign object.
def first := (SmArrayTarget.start.allocate {}).2
def array := (first.allocate (one Kind.direct.ref)).2
def second := (array.allocate {}).2
def pushed := second.setNode 11 (two Kind.direct.ref Kind.shared.ref)
def kinds := [Kind.direct,Kind.shared]

structure Outer : Prop where
  empty : first.node 11 = none
  literal : Allocated first [Kind.direct.ref] 11 array
  insert : SmSuperPattern.Pushed second 11 1 Kind.shared.ref (one Kind.direct.ref) pushed
  distinct : Kind.direct.ref ≠ Kind.shared.ref
  iterate : ∃ endState, Spread pushed 11 2 (kinds.map Kind.ref) endState

theorem outer : Outer := by
  refine ⟨rfl,SmSuperSpread.array_iff.mp rfl,pushSecond ⟨rfl,rfl,rfl⟩ _,by decide,?_⟩
  have enough : (SmSuperSpread.spread pushed 11 2).isSome = true := rfl
  cases step : SmSuperSpread.spread pushed 11 2 with
  | none => rw [step] at enough; cases enough
  | some pair =>
    obtain ⟨vs,t⟩ := pair
    have check : (SmSuperSpread.spread pushed 11 2).map Prod.fst = some (kinds.map Kind.ref) := rfl
    rw [step] at check
    cases check
    exact ⟨t,SmSuperSpread.spread_iff.mp step⟩

def Traversal (action : Kind → Prop) :=
  ∃ endState, Spread pushed 11 2 (kinds.map Kind.ref) endState ∧
    SmTypedLoop.Loop Kind.ref (fun k a b => action k ∧ b = a+1)
      (SmSuperSpread.start pushed 11) kinds (0:Nat) endState 2

theorem traverse {action} (all : ∀ k, action k) : Traversal action := by
  obtain ⟨t,view⟩ := outer.iterate
  exact ⟨t,view,SmTypedLoop.zip view.steps
    (.more ⟨all .direct,rfl⟩ (.more ⟨all .shared,rfl⟩ .done))⟩

end JsProof.Test262.SmTypedForeign
