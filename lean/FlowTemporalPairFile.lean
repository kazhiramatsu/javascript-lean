import FlowTemporalPairDomain
import FlowTemporalPairCanonical
import FlowTemporalPairHidden

/-!
Full source equivalence for the paired sample scripts. Declaration
eligibility is a syntactic consequence of the original reader. The
reference realm and every full realm admit a representative computed
from the input by canonical. Different witnesses to the original
relation may disagree on the symbol supply after the final done record.
The file equivalence therefore keeps the existential final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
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
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalBuiltin (Target)
open TemporalPair (Full assemble)
open TemporalMatrix (allowed)
open TemporalDistance.Example (realm world)

structure File (mode : Bool) (c : Context) (p : TemporalPair.Program) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  calendar : c.p.kind ≠ .yearMonth →
    (Target.method c.p.kind.family.name true "withCalendar").Listed
  exercised : !p.entries.isEmpty = true
  concrete : ∃ t b, TemporalDense.Pass (run mode c p realm {}) (world c.p) (fun _ => none) t b
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Full r c.p w → ∃ t b, TemporalDense.Pass (run mode c p r target) w a t b

theorem file_iff (ok : p.declarations.all allowed) :
    File strict c p ↔ TemporalPair.Verified strict c p := by
  constructor
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.calendar,h.exercised,(realized_iff ok).mp h.concrete,
      fun _ r w a target ready => (realized_iff ok).mp (h.universal _ r w a target ready)⟩
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.calendar,h.exercised,(realized_iff ok).mpr h.concrete,
      fun _ r w a target ready => (realized_iff ok).mpr (h.universal _ r w a target ready)⟩

theorem concrete_variation (ok : p.declarations.all allowed) (file : File strict c p) :
    ∃ t b u, TemporalDense.Pass (run strict c p realm {}) (world c.p) (fun _ => none) t b ∧
      TemporalDense.Pass (run strict c p realm {}) (world c.p) (fun _ => none) u b ∧
      u.heap = t.heap ∧ u.internal = t.internal ∧ u ≠ t := by
  obtain ⟨t,b,ran⟩ := file.concrete
  obtain ⟨u,replay,same,slots,diff⟩ := variation ok ran
  exact ⟨t,b,u,ran,replay,same,slots,diff⟩

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body c items p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (TemporalPair.read c) true items body ∧
    assemble items = some p ∧ File mode c p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalPair.Staged.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun spelled => and_congr_right fun parsed => file_iff (domain spelled parsed)


theorem constructed (strict : Bool) (ok : TemporalPair.verify c p) : File strict c p := by
  refine ⟨TemporalBuiltin.listed rfl,TemporalBuiltin.listed (TemporalMerge.known c.p.kind).1,
    TemporalDistance.known c.p c.sub,TemporalPair.member c.p,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2,?_,?_⟩
  · obtain ⟨_,t,b,_,ran,_⟩ := canonical_result strict ok (TemporalPair.available _) (fun _ => none) {}
    exact ⟨t,b,ran⟩
  · intro S r w a target live
    obtain ⟨_,t,b,_,ran,_⟩ := canonical_result strict ok live a target
    exact ⟨t,b,ran⟩

theorem pass {src header body : String} (cert : TemporalPair.Staged.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true) (strict : Bool) :
    Pass strict (script strict src) := by
  obtain ⟨c,tree,p,spelled,ok⟩ := cert
  exact ⟨header,body,c,tree.items,p,congrArg (script strict) bind,comment,tree.source,spelled,
    constructed strict ok⟩

end JsProof.Test262.TemporalPairComposition
