import Test262GeneratorMetaSyntax

/-!
ECMA-262 edition 16 §14.15.3. Separate the initial completion, optional catch evaluation in its updated store, and the unconditional finalizer. A missing result is outside the model. A thrown JS value is a first-class completion, including an explicitly thrown undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFlow
open GeneratorMeta (unpack repack)

inductive Result (V : Type) where
  | normal (slot : Option V)
  | thrown (payload : V)
  | returned (payload : V)
  | stop (label : Option String) (slot : Option V)
  | next (label : Option String) (slot : Option V)
  deriving DecidableEq

variable {V S : Type}

def Result.fill (v : V) : Result V → Result V
  | .normal none => .normal (some v)
  | .stop name none => .stop name (some v)
  | .next name none => .next name (some v)
  | other => other

def Result.normalExit : Result V → Bool
  | .normal _ => true
  | _ => false

def Result.fault : Result V → Option V
  | .thrown x => some x
  | _ => none

abbrev Outcome (S V : Type) := Result V × S
abbrev Action (S V : Type) := S → Option (Outcome S V)
abbrev Handler (S V : Type) := V → Action S V

def handle (k : Option (Handler S V)) (r : Outcome S V) : Option (Outcome S V) :=
  match k,r.1.fault with
  | some invoke,some x => invoke x r.2
  | _,_ => some r

inductive Handled : Option (Handler S V) → Outcome S V → Outcome S V → Prop
  | absent : Handled none r r
  | bypass : r.1.fault = none → Handled (some k) r r
  | caught : r.1.fault = some x → k x r.2 = some t → Handled (some k) r t

theorem handled_iff {k : Option (Handler S V)} {r t} :
    handle k r = some t ↔ Handled k r t := by
  constructor
  · intro h
    cases k with
    | none => cases h; exact .absent
    | some k =>
      unfold handle at h
      cases eq : r.1.fault with
      | none => rw [eq] at h;cases h;exact .bypass eq
      | some x => rw [eq] at h;exact .caught eq h
  · intro h
    cases h with
    | absent => rfl
    | bypass no => unfold handle;rw [no]
    | caught yes ok => unfold handle;rw [yes];exact ok

def restore (u : V) (r : Outcome S V) : Outcome S V := (r.1.fill u,r.2)

def clean (u : V) (f : Option (Action S V)) (r : Outcome S V) : Option (Outcome S V) :=
  match f with
  | none => some (restore u r)
  | some act => do
    let t ← act r.2
    pure (restore u (if t.1.normalExit then (r.1,t.2) else t))

inductive Cleaned (u : V) : Option (Action S V) → Outcome S V → Outcome S V → Prop
  | absent : Cleaned u none r (restore u r)
  | normal : f r.2 = some t → t.1.normalExit = true →
      Cleaned u (some f) r (restore u (r.1,t.2))
  | abrupt : f r.2 = some t → t.1.normalExit = false →
      Cleaned u (some f) r (restore u t)

theorem cleaned_iff {u : V} {f : Option (Action S V)} {r t} :
    clean u f r = some t ↔ Cleaned u f r t := by
  constructor
  · intro h
    cases f with
    | none => cases h;exact .absent
    | some f =>
      rw [clean] at h
      obtain ⟨w,ran,h⟩ := unpack h
      cases eq : w.1.normalExit with
      | false => rw [eq] at h;cases h;exact .abrupt ran eq
      | true => rw [eq] at h;cases h;exact .normal ran eq
  · intro h
    cases h with
    | absent => rfl
    | normal ran yes =>
      rw [clean]
      refine repack ran ?_
      rw [yes];rfl
    | abrupt ran no =>
      rw [clean]
      refine repack ran ?_
      rw [no];rfl

def run (u : V) (body : Action S V) (k : Option (Handler S V))
    (f : Option (Action S V)) (s : S) : Option (Outcome S V) := do
  let r ← body s
  let t ← handle k r
  clean u f t

def Execution (u : V) (body : Action S V) (k : Option (Handler S V))
    (f : Option (Action S V)) (s : S) (t : Outcome S V) :=
  ∃ r w, body s = some r ∧ Handled k r w ∧ Cleaned u f w t

theorem run_iff {u : V} {body : Action S V} {k f s t} :
    run u body k f s = some t ↔ Execution u body k f s t := by
  constructor
  · intro h
    obtain ⟨r,b,h⟩ := unpack h
    obtain ⟨w,c,d⟩ := unpack h
    exact ⟨r,w,b,handled_iff.mp c,cleaned_iff.mp d⟩
  · rintro ⟨_,_,b,c,d⟩
    exact repack b (repack (handled_iff.mpr c) (cleaned_iff.mpr d))

theorem Execution.deterministic {u : V} {body : Action S V} {k f s t w}
    (a : Execution u body k f s t) (b : Execution u body k f s w) : t = w :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Test262.TryFlow
