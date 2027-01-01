import FlowTemporalDurationRejectReads
import FlowTemporalFieldsBag

/-!
Reject an empty duration record with TypeError and a populated invalid
one with RangeError. Arithmetic uses zero defaults. Duration.with reads
the actual receiver slots instead. A valid duration provides no evidence
for the rejection profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalFields (unbranded unbranded_iff)

def classify (d : Duration) (xs : Fields) : Option Fault :=
  if present xs durationKeys then
    if (merge d xs).valid then none else some .range
  else some .type

theorem classify_iff : classify d xs = some f ↔ Invalid d xs f := by
  constructor
  · intro h
    rw [classify] at h
    split at h
    next present =>
      cases ok : (merge d xs).valid with
      | true => rw [ok] at h; cases h
      | false =>
        rw [ok] at h
        cases h
        exact .range (present_iff.mp present) ok
    next missing =>
      cases h
      exact .missing (fun hit => missing (present_iff.mpr hit))
  · intro h
    rw [classify]
    cases h with
    | missing no => rw [ite_eq_right (fun hit => no (present_iff.mp hit))]
    | range hit invalid => rw [ite_eq_left (present_iff.mpr hit),invalid]; rfl

def invalid (j : ObjectId) (d : Duration) : Code S Fault :=
  seq (unbranded j) <| (fields j durationKeys).bind fun xs => pick (classify d xs)

theorem invalid_iff : Runs sys (invalid j d) w f t ↔
    (∃ xs, Rejected w j d xs f) ∧ w = t := by
  rw [invalid,seq_iff]
  constructor
  · rintro ⟨_,plain,rest⟩
    obtain ⟨blank,rfl⟩ := unbranded_iff.mp plain
    obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨access,rfl⟩ := access_of_fields duration_unique read
    obtain ⟨ok,rfl⟩ := pick_iff.mp done
    exact ⟨⟨_,blank,access,classify_iff.mp ok⟩,rfl⟩
  · rintro ⟨⟨_,plain,access,bad⟩,rfl⟩
    obtain ⟨_,read,eq⟩ := fields_of_access sys duration_unique access
    exact ⟨_,unbranded_iff.mpr ⟨plain,rfl⟩,Runs.bind read
      (pick_iff.mpr ⟨classify_iff.mpr (invalid_transfer eq bad),rfl⟩)⟩

def defaults (c : TemporalDurationReject.Call) (i : ObjectId) : Code S Duration :=
  if c.updates then
    .read fun w =>
      match w.internal i with
      | some (.duration d) => .done d
      | _ => .blocked "missing duration receiver"
  else .done {}

theorem defaults_iff : Runs sys (defaults c i) w d t ↔
    ((c.updates = true ∧ w.internal i = some (.duration d)) ∨
      (c.updates = false ∧ d = {})) ∧ w = t := by
  rw [defaults]
  cases c.updates with
  | false =>
    constructor
    · intro h; cases h; exact ⟨.inr ⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨(⟨bad,_⟩ | ⟨_,rfl⟩),rfl⟩
      · cases bad
      · exact .done
  | true =>
    rw [ite_eq_left rfl,Runs.read_iff]
    constructor
    · intro h
      split at h
      next slot => cases h; exact ⟨.inl ⟨rfl,slot⟩,rfl⟩
      next => cases h
    · rintro ⟨(⟨_,slot⟩ | ⟨bad,_⟩),rfl⟩
      · rw [slot]; exact .done
      · cases bad

end JsProof.Test262.TemporalDurationRejectComposition
