import FlowTypedColumnWrites
import Test262TypedSetStoreWrites

/-! The set store records newest edits first. Execute them in time
order, checking the decoded scalar of each write at its own index.
Initial validity and the overwrite law recover readability for every
prefix, including all permitted NaN payload choices. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStoreComposition
open TypedSetStore
open Objects.TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open ByteConversions (Column)
open Objects.DataViews (History)
open TypedColumnPlans (writes writes_iff)
variable {e : Element} {f : Factory} {le : Bool} {w : Witness} {xs : Column}
  {a : Edit} {es : Edits} {log prior : History}
open Flow.Linear (require_iff)

def assertResult {W A : Type} [DecidableEq A] (op : Code W A) (expected : A) : Code W Unit :=
  op.bind fun actual => require (actual = expected) (.done ())

theorem assert_iff {W A : Type} [DecidableEq A] {op : Code W A}
    {x : A} {s t : W} :
    Trace (assertResult op x) s () t ↔ Trace op s x t := by
  rw [assertResult,Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,ran,ok⟩
    obtain ⟨rfl,last⟩ := require_iff.mp ok
    cases last
    exact ran
  · intro ran; exact ⟨x,t,ran,require_iff.mpr ⟨rfl,.done⟩⟩

def replay (w : Witness) (le : Bool) (xs : Column) : Edits → Code History Unit
  | [] => require (xs.length ≤ 10 ∧ w.length = some xs.length) <|
      assertResult (writes w le 0 xs) xs
  | a::es => (replay w le xs es).bind fun _ =>
      require (a.index < xs.length) <| assertResult (writes w le a.index [a.scalar]) [a.value]

theorem valid_iff {S A : Type} {q : Prop} [Decidable q] {op : Code S A} {s t : S} {x : A} :
    Trace (require q op) s x t ↔ q ∧ Trace op s x t := by
  rw [Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,require_iff]

theorem step_iff :
    Trace (replay w le xs (a::es)) [] () log ↔
      ∃ prior, Trace (replay w le xs es) [] () prior ∧ a.index < xs.length ∧
        TypedColumn.Writes w le a.index [a.scalar] [a.value] prior log := by
  rw [replay,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,earlier,ran⟩
    obtain ⟨fits,done⟩ := require_iff.mp ran
    exact ⟨u,Flow.VM.execution_iff.mpr earlier,fits,
      writes_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr done))⟩
  · rintro ⟨u,earlier,fits,wrote⟩
    exact ⟨(),u,Flow.VM.execution_iff.mp earlier,
      require_iff.mpr ⟨fits,Flow.VM.execution_iff.mp (assert_iff.mpr (writes_iff.mpr wrote))⟩⟩

theorem replay_iff : Trace (replay w le xs es) [] () log ↔ Applied w le xs es log := by
  induction es generalizing log with
  | nil =>
    rw [replay,valid_iff,assert_iff,writes_iff]
    constructor
    · rintro ⟨⟨size,bound⟩,written⟩
      refine .init written ⟨written.valid (fun _ m => nomatch m),size,bound,?_⟩
      intro pick allowed j v hit
      have value := written.read allowed hit
      rw [Nat.zero_add] at value
      exact value
    · intro applied
      cases applied with
      | init wrote seen => exact ⟨⟨seen.small,seen.size⟩,wrote⟩
  | cons a es ih =>
    rw [step_iff]
    constructor
    · rintro ⟨prior,old,fits,written⟩
      have earlier := ih.mp old
      have index : a.index < (image xs es).length := by rw [size]; exact fits
      exact .write earlier fits written (earlier.readable.overwrite (a:=a) index written)
    · intro applied
      cases applied with
      | write prior fits wrote _ => exact ⟨_,ih.mpr prior,fits,wrote⟩

end JsProof.Test262.TypedSetStoreComposition
