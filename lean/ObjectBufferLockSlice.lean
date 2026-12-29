import ObjectBufferLockWindow

/-!
A normal start conversion always precedes the end conversion, even if the first hook detached its receiver. Preserve each abrupt completion with intermediate state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock.Window
open JsProof.Values

abbrev Hook (S : Type) := Buffer → S → Option (Except Fault (Option Number) × Buffer × S)
abbrev Outcome (S : Type) := Result × Buffer × S

def refusal : Refusal → Fault
  | .shared => .shared
  | .slot => .slot
  | .detached => .detached

def slice (b : Buffer) (start stop : Hook S) (s : S) : Option (Outcome S) :=
  match enter .slice (some b) with
  | .denied why => some (.error (refusal why),b,s)
  | .bounds n =>
    match start b s with
    | none => none
    | some (.error e,t,u) => some (.error e,t,u)
    | some (.ok a,t,u) =>
      match stop t u with
      | none => none
      | some (.error e,v,w) => some (.error e,v,w)
      | some (.ok z,v,w) =>
        match finish v (bounds n a z) with
        | none => none
        | some result => some (result,v,w)
  | _ => none

inductive Sliced (b : Buffer) (start stop : Hook S) (s : S) : Outcome S → Prop where
  | denied : Entered .slice (some b) (.denied why) →
    Sliced b start stop s (.error (refusal why),b,s)
  | low : Entered .slice (some b) (.bounds n) →
    start b s = some (.error e,t,u) → Sliced b start stop s (.error e,t,u)
  | high : Entered .slice (some b) (.bounds n) →
    start b s = some (.ok a,t,u) → stop t u = some (.error e,v,w) →
    Sliced b start stop s (.error e,v,w)
  | normal : Entered .slice (some b) (.bounds n) →
    start b s = some (.ok a,t,u) → stop t u = some (.ok z,v,w) →
    Finished (bounds n a z) v result → Sliced b start stop s (result,v,w)

theorem slice_iff : slice b start stop s = some out ↔ Sliced b start stop s out := by
  constructor
  · intro ok
    rw [slice] at ok
    split at ok
    next r hit =>
      cases ok
      exact .denied (enter_iff.mp hit)
    next n hit =>
      have opened := enter_iff.mp hit
      split at ok
      · cases ok
      next _ _ _ startHit =>
        cases ok
        exact .low opened startHit
      next a t u startHit =>
        split at ok
        · cases ok
        next _ _ _ stopHit =>
          cases ok
          exact .high opened startHit stopHit
        next z v w stopHit =>
          split at ok
          · cases ok
          next _ decision =>
            cases ok
            exact .normal opened startHit stopHit (finish_iff.mp decision)
    · cases ok
  · intro ok
    cases ok with
    | denied gate => rw [slice,enter_iff.mpr gate]
    | low gate first => rw [slice,enter_iff.mpr gate,first]
    | high gate first last => simp only [slice,enter_iff.mpr gate,first,last]
    | normal gate first last done =>
      simp only [slice,enter_iff.mpr gate,first,last,finish_iff.mpr done]

theorem Sliced.unique {b} {a z : Hook S} {s out one} (d : Sliced b a z s out) (e : Sliced b a z s one) :
    out = one := Option.some.inj ((slice_iff.mpr d).symm.trans (slice_iff.mpr e))

theorem no_callbacks (cap : Option Nat) (start stop : Hook S) (s : S) :
    slice ⟨.detached cap,false⟩ start stop s =
      some (.error .detached,⟨.detached cap,false⟩,s) := rfl

theorem detached_first {start stop : Hook S} (entered : Entered .slice (some b) (.bounds n))
    (low : start b s = some (.ok a,t,u))
    (high : stop t u = some (.ok z,⟨.detached cap,flag⟩,w)) :
    slice b start stop s = some (.error .detached,⟨.detached cap,flag⟩,w) :=
  slice_iff.mpr (.normal entered low high .detached)

theorem Sliced.success {b} {start stop : Hook S} {s t u v} (ok : Sliced b start stop s (.ok v,t,u)) :
    ∃ n a mid trace z, Entered .slice (some b) (.bounds n) ∧
    start b s = some (.ok a,mid,trace) ∧ stop mid trace = some (.ok z,t,u) ∧
    v = Slice.interval n (a.getD .nan) z ∧ (bounds n a z).last ≤ t.slots.size := by
  cases ok with
  | normal ready first last result =>
    cases result with
    | ready hi => exact ⟨_,_,_,_,_,ready,first,last,agreed _ _ _,hi⟩

def omitted : Hook S := fun b s => some (.ok none,b,s)

theorem full (n : Nat) (cap : Option Nat) (f : Bool) (s : S) :
    slice ⟨.array n cap,f⟩ omitted omitted s =
      some (.ok ⟨0,n⟩,⟨.array n cap,f⟩,s) := by
  refine slice_iff.mpr (.normal (.bounds rfl) (a := none) (z := none) rfl rfl ?_)
  rw [defaults]
  exact .ready (Nat.le_refl n)

end JsProof.Objects.Buffers.Lock.Window
