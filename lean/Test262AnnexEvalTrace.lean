import Test262AnnexEvalStep

/-!
Normal statement sequence evaluation with UpdateEmpty. Count each dynamic assert.sameValue call exactly once. Declaration instantiation is invisible to that counter. A failed comparison or a missing target gives no trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (unpack repack)

def carry (prior current : Option V) : Option V :=
  match current with
  | some v => some v
  | none => prior

def run (home : Home) : Code → Option V → State → Option Outcome
  | [],prior,s => some (prior,s)
  | c::cs,prior,s => do
    let (v,t) ← step home s c
    run home cs (carry prior v) t

inductive Trace (home : Home) : Code → Option V → State → Outcome → Prop where
  | nil : Trace home [] prior s (prior,s)
  | cons : Step home s c (v,t) → Trace home cs (carry prior v) t out →
      Trace home (c::cs) prior s out

theorem run_iff {home cs prior s out} : run home cs prior s = some out ↔
    Trace home cs prior s out := by
  induction cs generalizing prior s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      rw [run] at ok
      obtain ⟨⟨v,t⟩,first,rest⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons first rest =>
        rw [run]
        exact repack (step_iff.mpr first) (ih.mpr rest)

theorem Trace.unique {h cs prior s out a} (one : Trace h cs prior s out)
    (two : Trace h cs prior s a) : out = a :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

def probes : Command → Nat
  | .assertion _ => 1
  | _ => 0

def claims : Code → Nat
  | [] => 0
  | c::cs => probes c + claims cs

theorem Step.count {home s c out} (h : Step home s c out) :
    out.2.checked = s.checked + probes c := by
  cases h with
  | block _ p => exact p.unchanged
  | declaration => rfl
  | assign h => exact (write_frames h).2.2
  | capture h =>
    obtain ⟨_,_,ok⟩ := unpack h
    obtain ⟨_,_,eq⟩ := unpack ok
    cases eq
    rfl
  | check _ => rfl

theorem Trace.count {home cs prior s out} (h : Trace home cs prior s out) :
    out.2.checked = s.checked + claims cs := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    have n := step.count
    dsimp only at n
    rw [ih,n,Nat.add_assoc,claims]

theorem ensure_count {home flag x s t} (ok : ensure home flag x s = some t) :
    t.checked = s.checked := by
  cases home with
  | caller =>
    rw [ensure] at ok
    split at ok <;> cases ok <;> rfl
  | global =>
    obtain ⟨_,_,eq⟩ := unpack ok
    cases eq
    rfl

theorem Aliases.count {decl home flag names s t}
    (ok : Aliases decl home flag names s t) : t.checked = s.checked := by
  induction ok with
  | nil => rfl
  | skip _ _ ih => exact ih
  | accept _ made _ ih => exact ih.trans (ensure_count made)

theorem Instantiated.count {home flag cs s t} (ok : Instantiated home flag cs s t) :
    t.checked = s.checked := by
  obtain ⟨u,aliases,bound⟩ := ok
  refine Eq.trans ?_ aliases.count
  cases h : ordinary cs <;> rw [h] at bound
  · cases bound; rfl
  · exact ensure_count bound
  · obtain ⟨_,_,bound,installed⟩ := (functions_precede ..).mp bound
    exact installed.unchanged.trans (ensure_count bound)

end JsProof.Test262.AnnexEval
