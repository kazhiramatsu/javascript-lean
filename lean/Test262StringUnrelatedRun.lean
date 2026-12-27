import Test262StringUnrelatedReadV
import Test262StringEditionRead

/-! All parsed calls have one common set of observations across editions.
ES2025 threads its actual wrapper allocations through successive requests.
The later edition resumes the intrinsic fallback on the original heap.
The list may contain more than one invocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringProtocolUnrelated
open Objects
open Strings.Protocol (Extends)
open StringScripts (World)
open StringEdition (Test Setup Own Listed Observed)
open Values (Text)

abbrev Program := StringEdition.Program
abbrev lexAll := StringEdition.lexAll
abbrev parse := StringEdition.parse

def accepts (p : Setup) (h : World) (x : Test) : Bool :=
  p.target.accepts x.call.pattern && StringEdition.supported x.call.pattern &&
    Strings.allowed x.call.subject &&
    decide (Objects.search h p.target.proto (key p x.call) 2 = some none) &&
    match StringReplace.convert x.call.pattern with
    | none => false
    | some q => decide (StringEdition.observe x.call q = some x.expected)

def Result (x : Test) : Prop :=
  Listed x.call.method ∧ Text.Representable x.call.subject ∧
    ∃ q, StringScripts.codec.asText x.call.input.pattern = some (.normal q) ∧
      Text.Representable q ∧ Observed x.call q x.expected

theorem accepted {p : Setup} {h origin : World} {x : Test}
    (own : Own p h) (kept : Extends origin h) (ok : accepts p origin x = true) :
    ∃ t, Dispatch p x.call origin h t ∧ Result x := by
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨kind,valid⟩,allowed⟩,hit⟩,yes⟩ := ok
  obtain ⟨t,ran⟩ := dispatch own kind valid (kept.preserves (search_iff.mpr hit)) origin
  refine ⟨t,ran,StringEdition.listed _,Strings.allowed_iff.mp allowed,?_⟩
  cases eq : StringReplace.convert x.call.pattern with
  | none => rw [eq] at yes;cases yes
  | some q =>
    rw [eq] at yes
    obtain ⟨rendered,small⟩ := StringReplace.converted eq
    exact ⟨q,rendered,small,StringEdition.observed (of_decide_eq_true yes)⟩

inductive History (p : Setup) (origin : World) : World → List Test → World → Prop where
  | empty : History p origin h [] h
  | next : Dispatch p x.call origin h t → Result x → History p origin t xs u →
      History p origin h (x :: xs) u

theorem History.frame (known : History p origin h xs t) : Extends h t := by
  induction known with
  | empty => exact fun _ _ hit => hit
  | next dispatch _ _ ih => exact dispatch.2.2.1.trans ih

theorem history (own : Own p h) (kept : Extends origin h)
    (ok : List.all xs (accepts p origin) = true) : ∃ t, History p origin h xs t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.empty⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,ran,answer⟩ := accepted own kept ok.1
    obtain ⟨u,more⟩ := ih ran.2.2.2.1 (kept.trans ran.2.2.1) ok.2
    exact ⟨u,.next ran answer more⟩

def check (p : Program) : Bool :=
  match StringEdition.prepare p.setup with
  | none => false
  | some h => (p.first :: p.remaining).all (accepts p.setup h)

def Verified (p : Program) : Prop :=
  ∃ origin final, StringEdition.Installed p.setup origin ∧ Own p.setup origin ∧
    History p.setup origin origin (p.first :: p.remaining) final ∧
    Extends origin final ∧ Own p.setup final

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next h ready =>
    obtain ⟨set,existsGetter⟩ := StringEdition.prepared ready
    obtain ⟨t,finished⟩ := history existsGetter (fun _ _ hit => hit) ok
    exact ⟨h,t,set,existsGetter,finished,finished.frame,keeps existsGetter finished.frame⟩

end JsProof.Test262.StringProtocolUnrelated
