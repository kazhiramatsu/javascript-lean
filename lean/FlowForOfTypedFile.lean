import FlowForOfTypedRounds
import FlowTypedArrayConcreteCreate
import Test262ForOfTyped

/-!
The list evaluator determines all comparisons and the completion.
Every accepted source also constructs a fresh fixed view and actual
byte-level VM runs for both byte orders and all initial memories.
The byte runs project onto the legacy realization, including the final
out-of-range read. No backing state supplied by a caller is trusted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}
open ByteConversions (Field)
open ForOfComposition (execute execute_eq)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Fixed)
open TypedArrayConversion (element signature)
open ForOf.Typed (Writes Initialization Mirrors converted)
variable {a : Fixed} {le : Bool} {i x : Nat} {f : Field} {h k : Bytes} {xs : List Nat}
open ForOf.Typed (Action applyEdit queue ByteRun)
variable {n : Nat} {w v : Scalar}

open TypedArrayInstances (initial)
open ForOf.Typed (array)
open TypedArrayConcreteComposition (create create_iff)

def allocated (p : Program) :=
  let kind := element p.field
  Trace (create (fun _ _ _ h => (.typeError,h)) kind p.values.length)
    initial () (initial.withArray kind p.values.length)

theorem allocated_iff : allocated p ↔
    TypedArrayInstances.Created (element p.field) p.values.length initial :=
  Flow.VM.execution_iff.trans (create_iff.trans (and_iff_left rfl))

def Live (p : Program) (r : Final World) :=
  let a := array p.field p.values.length
  allocated p ∧ ∀ (le : Bool) (h : Bytes), ∃ ready k,
    Trace (prepare a p.field le 0 p.values) h () ready ∧
    Trace (rounds a p.field le p.edit 4 p.start) ready r.state k ∧
    Mirrors a p.field le r.state.table k ∧
    r.state.index = a.count ∧ r.state.observations.length = 4 ∧
    Trace (read a p.field le r.state.index) k .undef k

theorem realized (tr : Live p r) : ForOf.Typed.Realized p r := by
  obtain ⟨built,all⟩ := tr
  refine ⟨allocated_iff.mp built,?_⟩
  intro le h
  obtain ⟨ready,k,writes,ran,mirror,index,count,last⟩ := all le h
  exact ⟨ready,k,filled writes,projection ran,mirror,index,count,(read_iff.mp last).1⟩

theorem live (size : p.values.length = 4) (slots : p.expected.length = 4)
    (ran : Trace (evaluate p) () r ()) (yes : Trace (observe p r) () () ()) : Live p r := by
  obtain ⟨all,edit,⟨n,v,pre,_,_⟩,used,_⟩ :=
    ForOf.Typed.execution ((evaluated p r).mp ran) ((observed p r).mp yes)
  refine ⟨allocated_iff.mpr (ForOf.Typed.allocation _ _),?_⟩
  intro le h
  let a := array p.field p.values.length
  have kind : a.kind = element p.field := rfl
  have room : 0 + p.values.length ≤ a.count := Nat.le_of_eq (Nat.zero_add _)
  obtain ⟨ready,writes⟩ := fill kind room all le h
  have start : Mirrors a p.field le p.start.table ready :=
    ForOf.Typed.initialized (filled writes) kind rfl
  obtain ⟨k,steps,last⟩ := simulate pre (Nat.le_of_eq slots) edit start
  have consumed : p.expected.length = r.state.expected.length + n := (projection steps).consumed
  rw [slots,used,List.length,Nat.zero_add] at consumed
  subst n
  have progress := (projection steps).count
  have count : r.state.index = a.count := progress.1.trans
    ((Nat.zero_add _).trans size.symm)
  exact ⟨ready,k,writes,steps,last,count,progress.2.trans (Nat.zero_add _),
    read_iff.mpr ⟨a.out_of_range (Nat.le_of_eq count.symm) _ le k,rfl⟩⟩

theorem checked {strict source} (ok : ForOfComposition.Pass profile strict source) :
    ∃ ts p r, LexedWith ForOf.lexAll strict source ts ∧ ForOf.Typed.read ts = some p ∧
      Trace (evaluate p) () r () ∧ Trace (observe p r) () () () ∧ Live p r ∧
      r.state.expected = [] ∧ datum r.state.index = datum p.count := by
  obtain ⟨ts,p,lexed,parsed,done⟩ := ok
  obtain ⟨r,ran,yes⟩ := ForOfComposition.observations.mp done
  obtain ⟨size,slots⟩ := ForOf.Typed.four parsed
  obtain ⟨_,_,_,empty,total⟩ :=
    ForOf.Typed.execution ((evaluated p r).mp ran) ((observed p r).mp yes)
  exact ⟨ts,p,r,lexed,parsed,ran,yes,live size slots ran yes,empty,total⟩

theorem visible {next : Nat} (before : Mirrors a f le xs h)
    (tr : Trace (write a f le (i+1) next) h () k) :
    Trace (read a f le (i+1)) k (.primitive (datum next)) k ∧
      Trace (read a f le i) k (a.get f.format le i h) k :=
  let shown := ForOf.Typed.visible_on_next before (written tr)
  ⟨read_iff.mpr ⟨shown.2.1,rfl⟩,read_iff.mpr ⟨shown.2.2,rfl⟩⟩

end JsProof.Test262.ForOfTypedComposition
