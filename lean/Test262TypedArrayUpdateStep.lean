import Test262TypedArrayUpdateObserve

/-! Sequence composition. Every captured field and every later write
are evaluated in source order on the same evolving block. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects
open TypedArrayWrite (Layout State)
open TypedArrayIndex (Classified)

def run : List Op → Frame → Option Frame
  | [],r => some r
  | op :: ops,r => do run ops (← step r op)

inductive Trace {S : Type} (c : Layout) : State S → Option Descriptor → List Op →
    State S → Option Descriptor → Prop where
  | nil : Trace c s saved [] s saved
  | next : Transition c s slot op t saved → Trace c t saved tail u final →
      Trace c s slot (op :: tail) u final

variable {S : Type} {c : Layout} {s t u : State S} {r final : Frame}

theorem trace (ok : Mirrors r.view c s) (ran : run ops r = some final) :
    ∃ t, Trace c s r.saved ops t final.saved ∧ Mirrors final.view c t := by
  induction ops generalizing r s with
  | nil => cases ran;exact ⟨s,.nil,ok⟩
  | cons op ops ih =>
    obtain ⟨next,done,later⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨t,now,after⟩ := simulate ok done
    obtain ⟨u,rest,returned⟩ := ih after later
    exact ⟨u,.next now rest,returned⟩

theorem Trace.join (first : Trace c s d xs t e) (second : Trace c t e ys u f) :
    Trace c s d (xs ++ ys) u f := by
  induction first with
  | nil => exact second
  | next front _ ih => exact .next front (ih second)

-- The optional throwing setter is shared by all the named
-- prototype properties. Its body cannot be reached by an indexed
-- assignment made directly to the typed receiver.
def setter : Objects.Properties.Fields := {setter := some (some TypedArrayStates.callbackId)}

def seed (o : Object) : List Key → Option Object
  | [] => some o
  | k :: keys => do
    let _ ← numeric k
    let next ← Objects.Properties.define o k setter
    seed next keys

inductive Installed : Object → List Key → Object → Prop where
  | nil : Installed o [] o
  | next {next last : Object} : Classified k (.numeric n) → Objects.Properties.Applied o k setter next →
      Installed next keys last → Installed o (k :: keys) last

theorem seed_iff : seed o keys = some finish ↔ Installed o keys finish := by
  constructor
  · intro yes
    induction keys generalizing o with
    | nil => cases yes;exact .nil
    | cons k rest ih =>
      obtain ⟨n,route,tail⟩ := Assign.bind_some_iff.mp yes
      obtain ⟨next,done,later⟩ := Assign.bind_some_iff.mp tail
      exact .next (numeric_iff.mp route) (Objects.Properties.define_iff.mp done) (ih later)
  · intro ok
    induction ok with
    | nil => rfl
    | next tag applied _ ih =>
      rw [seed,numeric_iff.mpr tag,Objects.Properties.define_iff.mpr applied];exact ih

end JsProof.Test262.TypedArrayUpdate
