import FlowTypedStorageIndexed
import FlowDataViewEvents
import ObjectBufferReplay

/-! Restore a chronological byte image from a newest-first log.
The chosen representation is checked at each actual write, including
an earlier write whose bytes are completely overwritten later. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedStorage
open Objects.DataViews (Update History Encoding Admits Bytes zeros replay)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {log : History} {pick : Encoding} {u : Update} {h t : Bytes}

def allowed (u : Update) (n : Nat) : Prop :=
  (u.variableNaN = false → n = u.word) ∧
  (u.variableNaN = true → u.format.decode (n % 256^u.span.width) = .primitive (.number .nan))

def applyWord (u : Update) (n : Nat) : Code Bytes Unit :=
  let valid := if u.variableNaN then
    decide (u.format.decode (n % 256^u.span.width) = .primitive (.number .nan))
    else decide (n = u.word)
  Flow.Linear.insist valid (.read fun s => .write (u.span.write n s) (.done ()))

theorem apply_word {n : Nat} : Trace (applyWord u n) h () t ↔ allowed u n ∧ u.span.write n h = t := by
  have step {p : Prop} [Decidable p] :
      Trace (Flow.Linear.insist (decide p) (.read fun s => .write (u.span.write n s) (.done ()))) h () t ↔
        p ∧ u.span.write n h = t := by
    rw [Trace,Flow.Linear.trace_iff,Flow.Linear.test]
    by_cases ok : p
    · rw [decide_eq_true ok,and_iff_right ok]
      exact ⟨fun hit => (Prod.mk.inj (Option.some.inj hit)).2,fun eq => by cases eq; rfl⟩
    · rw [decide_eq_false ok]
      exact ⟨fun hit => (nomatch hit),fun pair => False.elim (ok pair.1)⟩
  unfold applyWord allowed
  cases flag : u.variableNaN with
  | false =>
    dsimp only
    exact step.trans (and_congr ⟨fun val => ⟨fun _ => val,fun bad => nomatch bad⟩,
      fun ok => ok.1 rfl⟩ Iff.rfl)
  | true =>
    dsimp only
    exact step.trans (and_congr ⟨fun val => ⟨fun bad => (nomatch bad),fun _ => val⟩,
      fun ok => ok.2 rfl⟩ Iff.rfl)

def restore (pick : Encoding) : History → Code Bytes Unit
  | [] => .done ()
  | u::us => (restore pick us).bind fun _ => applyWord u (pick u)

theorem restore_iff : Trace (restore pick log) zeros () t ↔ Admits pick log ∧ replay pick log = t := by
  induction log generalizing t with
  | nil =>
    rw [restore,Trace,Flow.VM.execution_iff,Flow.Runs.done_iff]
    exact ⟨fun eq => ⟨fun _ no => (nomatch no),eq.2⟩,fun ok => ⟨rfl,ok.2⟩⟩
  | cons u us ih =>
    rw [restore,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,replay]
    constructor
    · rintro ⟨⟨⟩,_,first,last⟩
      obtain ⟨prior,rfl⟩ := ih.mp (Flow.VM.execution_iff.mpr first)
      obtain ⟨head,eq⟩ := apply_word.mp (Flow.VM.execution_iff.mpr last)
      refine ⟨?_,eq⟩
      intro edit hit
      cases hit with
      | head => exact head
      | tail _ m => exact prior _ m
    · rintro ⟨all,rfl⟩
      exact ⟨(),_,Flow.VM.execution_iff.mp (ih.mpr ⟨all.tail,rfl⟩),
        Flow.VM.execution_iff.mp (apply_word.mpr ⟨all _ (.head _),rfl⟩)⟩

def ReadAll (w : Objects.TypedArrays.Witness) (le : Bool) (log : History)
    (xs : ByteConversions.Column) :=
  ∀ pick mem, Trace (restore pick log) zeros () mem → Indexed w le mem xs

theorem all_iff {w : Objects.TypedArrays.Witness} {le : Bool} {xs : ByteConversions.Column} :
    ReadAll w le log xs ↔ ∀ pick, Admits pick log → TypedSpan.Indexed w le (replay pick log) xs := by
  constructor
  · intro all pick good
    exact indexed_iff.mp (all pick _ (restore_iff.mpr ⟨good,rfl⟩))
  · intro all pick mem restored
    obtain ⟨good,rfl⟩ := restore_iff.mp restored
    exact indexed_iff.mpr (all pick good)

end JsProof.Test262.TypedStorage
