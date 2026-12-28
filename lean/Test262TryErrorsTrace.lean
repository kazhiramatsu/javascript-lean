import Test262TryErrorsFlow

/-!
For each source assertion, identify the fresh error instance, its error data brand, the exact property-reading order, the final heap after conversion and the resulting representable UTF-16 text. Every trial in a successful trace has such a witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryErrors
open JsProof.Values (Text)
open ErrorFamily (World)
open GeneratorMeta (V unpack repack)

theorem Passed.observes {p s t} (ok : Passed p s t) :
    ∃ i h u name msg, p.call.create (p.start s).world = some (.object i,h) ∧
      (p.start s).world.heap.node i = none ∧ h.role i = .instanceData ∧
      Objects.ErrorText.ReadField ops calls h.heap i Objects.ErrorText.nameKey
        Objects.ErrorText.defaultName (.normal name,u) ∧
      Objects.ErrorText.ReadField ops calls u i Objects.ErrorText.messageKey []
        (.normal msg,t.world.heap) ∧ p.expected = Objects.ErrorText.join name msg ∧
      Text.Representable p.expected := by
  obtain ⟨v,h,w,made,printed,eq,_⟩ := consumed_iff.mp ok
  obtain ⟨_,_,i,_,_,rfl,fresh,data,_⟩ := creates made
  obtain ⟨j,name,u,msg,same,first,second,answer,bounds⟩ := converted printed
  cases same
  have world : t.world = w := by
    rw [eq,Trial.commit]
    cases p.cleanup <;> rfl
  exact ⟨i,h,u,name,msg,made,fresh,data,first,world.symm ▸ second,answer,bounds⟩

abbrev Program := List Trial

def run : Program → State → Option State
  | [],s => some s
  | p::ps,s => do run ps (← trial p s)

inductive Trace : Program → State → State → Prop where
  | done : Trace [] s s
  | more : Passed p s t → Trace ps t u → Trace (p::ps) s u

theorem run_iff {ps s t} : run ps s = some t ↔ Trace ps s t := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro hit;cases hit;exact .done
    · intro ok;cases ok;rfl
  | cons p ps ih =>
    constructor
    · intro hit
      rw [run] at hit
      obtain ⟨_,ok,tail⟩ := unpack hit
      exact .more (trial_iff.mp ok) (ih.mp tail)
    · intro ok
      cases ok with
      | more hit rest =>
        rw [run]
        exact repack (trial_iff.mpr hit) (ih.mpr rest)

theorem Trace.member {ps s t} (ok : Trace ps s t) {p} (mem : p ∈ ps) :
    ∃ a b, Passed p a b := by
  induction ok with
  | done => cases mem
  | more hit _ ih =>
    cases mem with
    | head => exact ⟨_,_,hit⟩
    | tail _ h => exact ih h

def Observed (p : Program) := ∃ t, Trace p {} t
def check (p : Program) := (run p {}).isSome

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro good
    cases h : run p {} with
    | none => rw [check,h] at good;cases good
    | some t => exact ⟨_,run_iff.mp h⟩
  · rintro ⟨_,ran⟩;rw [check,run_iff.mpr ran];rfl

end JsProof.Test262.TryErrors
