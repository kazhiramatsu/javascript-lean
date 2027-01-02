import JModelLegacyLookup
import JModelRequestChain

/-!
Follow the prototype request without a heap-size bound. One expansion
uses the same visit as the bounded profile. Completion requires a finite
derivation. Running out of depth cannot manufacture an undefined value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Objects (Heap ObjectId Key Descriptor Outcome)
open Objects.Legacy (Operations Method Action Side)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain lift atomic)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Operations S} {h t : Heap S} {out : Objects.Completion Objects.Value}
variable {p : Parts S Q R} {side : Side} {i n : Nat} {k : Key}

open Objects.Legacy (Lookup)
abbrev Response := Objects.Completion Objects.Value

def expand (ops : Operations S) (side : Side) (k : Key) :
    Flow.Expansion (Heap S) ObjectId Response := fun i => visit (closed ops) side k i .send

def depth (ops : Operations S) (side : Side) (k : Key) :
    RequestLayer.Chain (Heap S) ObjectId Response :=
  fun n i h => Objects.Legacy.lookup ops side k h i n

theorem visit_eq (n : Nat) (i : ObjectId) (h : Heap S) :
    depth ops side k (n+1) i h =
      RequestLayer.run (depth ops side k n) (expand ops side k i) h := by
  rw [depth,Objects.Legacy.lookup,expand,visit,next,RequestLayer.sequence]
  dsimp only [closed,lift]
  rw [RequestLayer.atomic]
  cases ops.own h i k with
  | none => rfl
  | some pair =>
    obtain ⟨c,u⟩ := pair
    cases c with
    | typeError | throwValue => rfl
    | normal d =>
      cases d with
      | some => rfl
      | none =>
        dsimp only [Bind.bind,Option.bind,Objects.Outcome.bind,Flow.ObjectEffect.continueWith]
        rw [next,RequestLayer.sequence,RequestLayer.atomic]
        cases ops.parent u i with
        | none => rfl
        | some pair =>
          obtain ⟨c,v⟩ := pair
          cases c with
          | typeError | throwValue => rfl
          | normal j =>
            cases j with
            | none => rfl
            | some j => exact (RequestLayer.receive (depth ops side k n) j v).symm

theorem extend {answer : Outcome S Objects.Value}
    (ok : Lookup ops side k h i n answer) (extra : Nat) : Lookup ops side k h i (n+extra) answer := by
  induction ok with
  | ownError a => rw [Nat.succ_add]; exact .ownError a
  | ownThrow a => rw [Nat.succ_add]; exact .ownThrow a
  | found a => rw [Nat.succ_add]; exact .found a
  | parentError a b => rw [Nat.succ_add]; exact .parentError a b
  | parentThrow a b => rw [Nat.succ_add]; exact .parentThrow a b
  | endOfChain a b => rw [Nat.succ_add]; exact .endOfChain a b
  | next a b _ ih => rw [Nat.succ_add]; exact .next a b ih

theorem walk : RequestLayer.Implements (expand ops side k) (depth ops side k) where
  zero := fun _ _ => rfl
  step := visit_eq
  stable := by
    intro n m le i h r t hit
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (extend (Objects.Legacy.lookup_iff.mp hit) extra).run

abbrev Walk (ops : Operations S) (side : Side) (k : Key) (h : Heap S) (i : ObjectId)
    (out : Response) (t : Heap S) :=
  Flow.VM.Trace (expand ops side k) (Flow.VM.start (.send i) h) (Flow.VM.start (.done out) t)

theorem terminates :
    Walk ops side k h i out t ↔ ∃ n, Lookup ops side k h i n (out,t) := by
  rw [Walk,walk.trace]
  exact exists_congr fun _ => Objects.Legacy.lookup_iff

theorem unbounded (ok : Matches sys ops p) (hit : Runs sys (search p side k n i) h out t) :
    Walk ops side k h i out t :=
  terminates.mpr ⟨n,(found_iff ok).mp hit⟩

theorem eventual :
    Walk ops side k h i out t ↔ ∃ n, ∀ m, n ≤ m →
      Objects.Legacy.lookup ops side k h i m = some (out,t) := by
  rw [terminates]
  constructor
  · rintro ⟨n,hit⟩
    exact ⟨n,fun m h => walk.stable h i _ _ _ hit.run⟩
  · rintro ⟨n,hit⟩
    exact ⟨n,Objects.Legacy.lookup_iff.mp (hit n (Nat.le_refl n))⟩

end JsProof.JSCert.Registered.Accessors
