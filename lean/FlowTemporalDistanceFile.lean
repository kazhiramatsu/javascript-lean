import FlowTemporalDistanceProjection

/-!
Distance scripts compose in both modes. Proofs include a concrete
realm and every live realm with an admissible declaration target.
Pass preserves original source spelling. The derivation from a staged
certificate uses canonical_result independently of the original Pass
theorem. The equivalence also holds for arbitrary script spellings.
The canonical machine's progress requires a well-scoped script and a
successful symbolic trace. Its return alone is not the acceptance test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalBuiltin (Target listed)
open TemporalDistance (Live Allowed)
open TemporalDistance.Example (realm world)

structure File (mode : Bool) (c : Context) (xs : List Action) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  concrete : ∃ t b, TemporalDense.Pass (run mode c xs realm {}) (world c.p) (fun _ => none) t b
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Live r c.p w → Allowed xs target → ∃ t b, TemporalDense.Pass (run mode c xs r target) w a t b

theorem file_iff (ok : xs.all allowed) :
    File strict c xs ↔ TemporalDistance.Verified strict c xs := by
  constructor
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,(realized_iff ok).mp h.concrete,
      fun _ r w a target live can => (realized_iff ok).mp (h.universal _ r w a target live can)⟩
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,(realized_iff ok).mpr h.concrete,
      fun _ r w a target live can => (realized_iff ok).mpr (h.execute _ r w a target live can)⟩

theorem constructed (mode : Bool) (ok : xs.all allowed) (accepted : TemporalDistance.verify c xs) :
    File mode c xs := by
  obtain ⟨distinct,work⟩ := Bool.and_eq_true_iff.mp accepted
  split at work
  · next last performed =>
    have trace := segment_iff.mpr performed
    refine ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalDistance.known c.p c.sub,?_,?_⟩
    · obtain ⟨_,t,b,_,pass,_⟩ := canonical_result mode ok (TemporalDistance.Example.live c.p)
        (target:={}) (fun _ => ⟨rfl,rfl⟩) (fun _ => none) distinct trace work
      exact ⟨t,b,pass⟩
    · intro S r w a target live can
      obtain ⟨_,t,b,_,pass,_⟩ := canonical_result mode ok live can a distinct trace work
      exact ⟨t,b,pass⟩
  · contradiction

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body c items, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (TemporalDistance.read c) true items body ∧ File mode c items

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalDistance.Staged.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun spelled => file_iff (domain spelled)

theorem pass {src header body : String} (cert : TemporalDistance.Staged.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) bind,comment,cert.tree.source,
    constructed strict (domain cert.tree.source) cert.accepted⟩

end JsProof.Test262.TemporalDistanceComposition
