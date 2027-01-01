import FlowTemporalMatrixHidden

/-!
Trace equivalence for the date, year-month, date-time and zoned matrices.
All modes use the original fragment parser and the same realm hypotheses.
The source restriction is derived from Spells and assemble alone.

Execution here checks a supplied finite witness by running a Flow program
and proving its returned obligations. The executable heap is derived from
the initial world. Legacy arrays permit variation of unobserved metadata.
Execution equivalence therefore holds at every fixed output, and does
not assert a unique final symbol supply or a fully determined slot map.
TemporalDense.allocate, canonical_yield and canonical_stop give concrete
choices. Their heap projections are forced by array_projection and
projection. Theorem variation exposes the residual choice even after the
last loop iteration. Script success quantifies over all admitted initial heaps,
calendar stores and targets, and requires a concrete example as well.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalBuiltin (Target)
open TemporalMatrix (Ready allowed assemble)
open TemporalDistance.Example (realm world)

structure File (mode : Bool) (c : Context) (p : TemporalMatrix.Program) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  exercised : p.entries.any (fun q => !q.units.isEmpty)
  concrete : ∃ t b, TemporalDense.Pass (run mode c p realm {}) (world c.p) (fun _ => none) t b
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Ready r c.p w → ∃ t b, TemporalDense.Pass (run mode c p r target) w a t b

theorem file_iff (ok : p.declarations.all allowed) :
    File strict c p ↔ TemporalMatrix.Verified strict c p := by
  constructor
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.exercised,(realized_iff ok).mp h.concrete,
      fun _ r w a target ready => (realized_iff ok).mp (h.universal _ r w a target ready)⟩
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.exercised,(realized_iff ok).mpr h.concrete,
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
    IteratorFragments.Spells (TemporalMatrix.read c) true items body ∧
    assemble items = some p ∧ File mode c p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalMatrix.Staged.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun spelled => and_congr_right fun parsed => file_iff (domain spelled parsed)

theorem pass {src header body : String} (cert : TemporalMatrix.Staged.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true) (strict : Bool) :
    Pass strict (script strict src) := pass_iff.mpr (TemporalMatrix.Staged.pass cert bind comment strict)

end JsProof.Test262.TemporalMatrixComposition
