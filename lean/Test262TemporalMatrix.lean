import Test262TemporalMatrixScript

/-!
Each successful replay includes the nested array construction, both
iteration histories, at least one duration comparison, and a concrete
witness. All permitted initial heaps and both Script modes are covered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalBuiltin (Target listed)
open TemporalDistance.Example (world realm)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}

structure Verified (strict : Bool) (c : Context) (p : Program) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  exercised : p.entries.any (fun q => !q.units.isEmpty)
  concrete : Realized strict c p realm (world c.p) (fun _ => none) {}
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Ready r c.p w → Realized strict c p r w a target

theorem verified (strict : Bool) (ok : verify c p) : Verified strict c p :=
  ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalDistance.known c.p c.sub,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2,
    realized strict ok (available _) _ _,fun _ _ _ a target live => realized strict ok live a target⟩

namespace Staged

def Pass (mode : Bool) (effective : String) :=
  ∃ header body c items p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (read c) true items body ∧ assemble items = some p ∧ Verified mode c p

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨c,tree,p,source,ok⟩ := cert
  exact ⟨header,body,c,tree.items,p,congrArg (script strict) bind,comment,tree.source,source,
    verified strict ok⟩

end Staged

end JsProof.Test262.TemporalMatrix
