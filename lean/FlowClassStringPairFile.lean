import FlowClassStringPairStep

/-! Repeated string comparisons preserve both Script modes and the last
    completion. A declaration alone does not erase an earlier completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPair.PairFlow
open Objects (Key)
open Flow.Linear (effect sequence machine fetch insist isolate)
open Flow.Linear.Query (Reads)
open StringScripts (World State)
open StringScripts.StringFlow (Code V fire fires)
open GeneratorMeta (key num)
open StringCreation.CreationFlow (call call_iff kind kind_reads verify verify_effect)

def Trace (x : Frame) (xs : Program) (t : Frame) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Steps x xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append


theorem result {f xs t} (done : Trace f xs t) :
    t.completion = if sawGuard xs then .undef else f.completion :=
  completion (trace_iff.mp done)

def Complete (strict : Bool) (p : Program) : Prop := ∃ t, Trace (start strict) p t

theorem complete_iff {strict p} : Complete strict p ↔ succeeds strict p = true :=
  ⟨fun ⟨t,ran⟩ => succeeds_iff.mpr ⟨t,trace_iff.mp ran⟩,fun ok =>
    let ⟨t,hit⟩ := succeeds_iff.mp ok
    ⟨t,trace_iff.mpr hit⟩⟩

theorem both_iff {p} : (∀ strict, Complete strict p) ↔ check p = true := by
  rw [check_iff]
  exact ⟨fun done strict => succeeds_iff.mp (complete_iff.mp (done strict)),
    fun ok strict => complete_iff.mpr (succeeds_iff.mpr (ok strict))⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Complete strict p

theorem pass_iff {strict src} : Pass strict src ↔ StringPair.Pass strict src :=
  ⟨fun ⟨ts,p,tok,ps,t,done⟩ => ⟨ts,p,t,tok,ps,trace_iff.mp done⟩,
    fun ⟨ts,p,t,tok,ps,done⟩ => ⟨ts,p,tok,ps,t,trace_iff.mpr done⟩⟩

end JsProof.Test262.StringPair.PairFlow
