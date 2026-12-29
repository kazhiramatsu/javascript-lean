import Test262TemporalDurationRejectRealm

/-!
Reach every duration component in alphabetical order, converting each
present Number before the next read. No matching name is a TypeError,
including when an object has many unrelated own properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

def integral : Option Scalar → Bool
  | none => true
  | some (.integer z) => decide (z.natAbs ≤ 2^53)
  | _ => false

inductive Converted : Option Scalar → Prop where
  | missing : Converted none
  | present {z} : (TemporalConstruct.Literal.integer z).Exact → Converted (some (.integer z))

theorem converted {v} (ok : integral v = true) : Converted v := by
  cases v with
  | none => exact .missing
  | some v =>
    cases v with
    | yes => cases ok
    | integer z => exact .present (TemporalConstruct.Literal.exact_value ok)

inductive Access (w : World S) (j : ObjectId) (xs : Fields) : List Part → Prop where
  | done : Access w j xs []
  | more {k ks} : ReadAt w j k (get k xs) → Converted (get k xs) →
      Access w j xs ks → Access w j xs (k::ks)

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault}

def scan (xs : Fields) (ks : List Part) := ks.all fun k => integral (get k xs)

theorem access (h : Stored r fn w a j) (clean : Pristine r fn w)
    (ok : scan a.fields ks = true) : Access w j a.fields ks := by
  induction ks with
  | nil => exact .done
  | cons k ks ih =>
    rw [scan,List.all_cons,Bool.and_eq_true] at ok
    exact .more (read h clean k) (converted ok.1) (ih ok.2)

def AnyField (xs : Fields) (ks : List Part) :=
  ∃ k, k ∈ ks ∧ ∃ v, get k xs = some v

def present (xs : Fields) (ks : List Part) := ks.any fun k => (get k xs).isSome

theorem present_iff : present xs ks = true ↔ AnyField xs ks := by
  induction ks with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons k ks ih =>
    rw [present,List.any_cons,Bool.or_eq_true,← show present xs ks =
      ks.any (fun k => (get k xs).isSome) from rfl,ih]
    constructor
    · intro h
      cases h with
      | inl first =>
        cases g : get k xs with
        | none => rw [g] at first; cases first
        | some v => exact ⟨k,.head _,_,g⟩
      | inr rest =>
        obtain ⟨p,m,hit⟩ := rest
        exact ⟨p,.tail _ m,hit⟩
    · rintro ⟨p,m,v,hit⟩
      cases m with
      | head => exact .inl (by rw [hit]; rfl)
      | tail _ later => exact .inr ⟨p,later,_,hit⟩

end JsProof.Test262.TemporalDurationReject
