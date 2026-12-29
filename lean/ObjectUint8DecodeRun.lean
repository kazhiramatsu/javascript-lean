import ObjectUint8DecodeBound

/-!
Read one code unit or finish, stopping immediately when no capacity remains. Every execution yields the same bounded prefix and the same abrupt flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4136

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

inductive Runs (url : Bool) (mode : Tail) : Nat → Nat → Pending → Text → Decoded → Prop where
  | full : Runs url mode 0 seen p s (halt false)
  | eof : cap ≠ 0 → Runs url mode cap seen p [] (finish mode seen p)
  | stop : cap ≠ 0 → advance url cap p u = .stop bad →
      Runs url mode cap seen p (u::us) (halt bad)
  | next : cap ≠ 0 → advance url cap p u = .next q →
      Runs url mode cap (seen+1) q us r → Runs url mode cap seen p (u::us) r
  | emit : cap ≠ 0 → advance url cap p u = .emit x y z →
      Runs url mode (cap-3) 0 .start us r →
      Runs url mode cap seen p (u::us) (commit (seen+1) x y z r)

variable {url : Bool} {mode : Tail} {cap seen : Nat} {p : Pending} {s : Text} {r : Decoded}

theorem scan_runs : Runs url mode cap seen p s (scan url mode cap seen p s) := by
  induction s generalizing cap seen p with
  | nil =>
    by_cases exhausted : cap = 0
    · subst cap; exact .full
    rw [scan,ite_eq_right exhausted]
    exact .eof exhausted
  | cons u us ih =>
    by_cases exhausted : cap = 0
    · subst cap; exact .full
    rw [scan,ite_eq_right exhausted]
    cases step : advance url cap p u with
    | next => exact .next exhausted step ih
    | emit => exact .emit exhausted step ih
    | stop => exact .stop exhausted step

theorem Runs.exact (ok : Runs url mode cap seen p s r) : scan url mode cap seen p s = r := by
  induction ok with
  | @full _ _ src => cases src <;> rfl
  | eof room => rw [scan,ite_eq_right room]
  | stop room step => rw [scan,ite_eq_right room,step]
  | next room step _ ih => rw [scan,ite_eq_right room,step]; exact ih
  | emit room step _ ih => rw [scan,ite_eq_right room,step]; dsimp only; rw [ih]

theorem scan_iff : scan url mode cap seen p s = r ↔ Runs url mode cap seen p s r :=
  ⟨fun eq => eq ▸ scan_runs,Runs.exact⟩

theorem Runs.deterministic (ok : Runs url mode cap seen p s r)
    (other : Runs url mode cap seen p s q) : r = q := ok.exact.symm.trans other.exact

theorem current_valid (ok : p.Valid cap) (room : cap ≠ 0) (step : advance url cap p u = state) :
    Step.Valid cap state := step ▸ advance_valid ok room

theorem Runs.bounds (ok : Runs url mode cap seen p s r) (valid : p.Valid cap) :
    Bounded (seen + s.length) cap r := by
  induction ok with
  | full => exact halt_bound _
  | eof room => exact finish_bound valid room
  | stop => exact halt_bound _
  | next room step _ ih =>
    have safe := current_valid valid room step
    have fit := ih safe
    rw [Nat.succ_add] at fit
    exact fit
  | emit room step _ ih =>
    have safe := current_valid valid room step
    have fit := ih True.intro
    rw [Nat.zero_add] at fit
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact commit_bound safe fit

def Decodes (url : Bool) (mode : Tail) (s : Text) (cap : Nat) :=
  Runs url mode cap 0 .start s

theorem decode_iff : decode url mode s cap = r ↔ Decodes url mode s cap r := scan_iff

theorem Decodes.bounds (ok : Decodes url mode s cap r) : Bounded s.length cap r := by
  have fit := Runs.bounds ok True.intro
  rw [Nat.zero_add] at fit
  exact fit

theorem decode_bound (url mode) (s : Text) (cap : Nat) : Bounded s.length cap (decode url mode s cap) :=
  Decodes.bounds scan_runs

end JsProof.Objects.Uint8Text.Base64
