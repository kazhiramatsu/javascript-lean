import Test262AnnexGlobalPublish

/-!
Verify the original descriptor before publishing f. After the host's second Script, check any f() result and the final descriptor, including deletion of a hidden configurable property. The first probe is non-destructive even in the hidden case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexGlobal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Literal Block Form Reader enter get invoke)
open AnnexProperty (Initial self view expectation afterProbe allowed permit)
open AnnexOverwrite (Flags realm globalId)

def finish (p : Program) (s : State) : Option State := do
  match p.initial,p.last with
  | .fresh,none => pure s
  | .fixed,none =>
    let v ← get s .global .f
    verify (flags .fixed) false v s
  | .hidden,some expected =>
    let v ← get s .global .f
    let r ← invoke s v
    guard (Properties.same r expected.value)
    verify (flags .hidden) false v s
  | _,_ => none

inductive Finished (p : Program) (s : State) : State → Prop
  | direct : p.initial = .fresh → p.last = none → Finished p s s
  | locked : p.initial = .fixed → p.last = none → get s .global .f = some v →
      Verified (flags .fixed) false v s t → Finished p s t
  | hidden : p.initial = .hidden → p.last = some e → get s .global .f = some v →
      invoke s v = some e.value → Verified (flags .hidden) false v s t → Finished p s t

theorem finish_iff : finish p s = some t ↔ Finished p s t := by
  constructor
  · intro ok
    unfold finish at ok
    split at ok
    next k last => cases ok;exact .direct k last
    next k last =>
      obtain ⟨_,read,check⟩ := unpack ok
      exact .locked k last read (verify_iff.mp check)
    next e k last =>
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,call,ok⟩ := unpack ok
      obtain ⟨_,eq,check⟩ := unpack ok
      cases (Properties.same_iff ..).mp (allowed eq)
      exact .hidden k last read call (verify_iff.mp check)
    next => cases ok
  · intro done
    unfold finish
    cases done with
    | direct k last => rw [k,last];rfl
    | locked k last read check =>
      rw [k,last]
      exact repack read (verify_iff.mpr check)
    | hidden k last read call check =>
      rw [k,last]
      exact repack read (repack call (repack (permit ((Properties.same_iff ..).mpr rfl))
        (verify_iff.mpr check)))

def run (p : Program) : Option State := do
  let k := p.initial
  let s ← setup k p.block.form
  AnnexProperty.observe p.expected s
  let t ← verify (flags k) k.prior k.value s
  let u ← activate k p.block.form t
  let v ← store p.block u
  finish p v

structure Steps (p : Program) (s t u v out : State) : Prop where
  outer : setup p.initial p.block.form = some s
  read : get s .global .f = some p.expected.value
  helper : Verified (flags p.initial) p.initial.prior p.initial.value s t
  next : activate p.initial p.block.form t = some u
  publication : Published p.block u v
  last : Finished p v out

def Runs (p : Program) (out : State) := ∃ s t u v, Steps p s t u v out

theorem run_iff : run p = some out ↔ Runs p out := by
  constructor
  · intro ok
    obtain ⟨_,outer,ok⟩ := unpack ok
    obtain ⟨⟨⟩,read,ok⟩ := unpack ok
    obtain ⟨_,helper,ok⟩ := unpack ok
    obtain ⟨_,next,ok⟩ := unpack ok
    obtain ⟨_,act,last⟩ := unpack ok
    exact ⟨_,_,_,_,outer,AnnexProperty.observe_iff.mp read,verify_iff.mp helper,next,
      store_iff.mp act,finish_iff.mp last⟩
  · rintro ⟨_,_,_,_,steps⟩
    exact repack steps.outer (repack (AnnexProperty.observe_iff.mpr steps.read)
      (repack (verify_iff.mpr steps.helper) (repack steps.next
      (repack (store_iff.mpr steps.publication) (finish_iff.mpr steps.last)))))

theorem Runs.unique (left : Runs p v) (right : Runs p t) : v = t :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem Steps.restored (done : Steps p s t u v out) : t = s := by
  have h := done.helper
  cases k : p.initial <;> rw [k] at h
  · exact h.fixed rfl
  · exact h.restore
  · exact h.restore

theorem Steps.prepared (done : Steps p s t u v out) : Prepared p.initial p.block.form s u := by
  have ready := done.next
  rw [done.restored] at ready
  exact AnnexGlobal.prepared done.outer ready

theorem Steps.expected (done : Steps p s t u v out) : p.expected.value = p.initial.value :=
  Option.some.inj (done.read.symm.trans (repack done.prepared.original rfl))

end JsProof.Test262.AnnexGlobal
