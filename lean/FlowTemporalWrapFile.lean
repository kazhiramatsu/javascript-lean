import FlowTemporalWrapRun

/-!
Both Script modes are checked from their original spelling. A valid
realm supplies the real method, iteration and prototype contracts.
The endpoint equivalence holds for every output of the original rules,
including harmless choices of hidden iterator-result metadata. In the
forward certificate construction, canonical_result computes one specific
end state with fresh unbranded array and iterator entries. This existence
does not imply uniqueness of those hidden slots in the source relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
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
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalBuiltin (Target listed)
open TemporalMatrix (Ready)
open TemporalWrap (assemble)
open TemporalDistance.Example (realm world)
variable {p : Bool × List Block}

structure File (mode : Bool) (c : Context) (p : Bool × List Block) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  exercised : (!p.2.isEmpty) = true
  concrete : ∃ t b, TemporalDense.Pass (run mode c p realm {}) (world c.p) (fun _ => none) t b
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Ready r c.p w → ∃ t b, TemporalDense.Pass (run mode c p r target) w a t b

theorem file_iff :
    File strict c p ↔ TemporalWrap.Verified strict c p := by
  constructor
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.exercised,realized_iff.mp h.concrete,
      fun _ r w a target ready => realized_iff.mp (h.universal _ r w a target ready)⟩
  · intro h
    exact ⟨h.duration,h.fromDate,h.method,h.exercised,realized_iff.mpr h.concrete,
      fun _ r w a target ready => realized_iff.mpr (h.universal _ r w a target ready)⟩

theorem constructed (strict : Bool) (ok : TemporalWrap.verify c p) : File strict c p := by
  obtain ⟨ne,tests⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalDistance.known c.p c.sub,
    ne,?_,?_⟩
  · obtain ⟨_,t,b,_,pass,_⟩ := canonical_result strict (p:=p) (TemporalMatrix.available c.p)
      {} (fun _ => none) tests
    exact ⟨t,b,pass⟩
  · intro S r w a target ready
    obtain ⟨_,t,b,_,pass,_⟩ := canonical_result strict (p:=p) ready target a tests
    exact ⟨t,b,pass⟩

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body c items p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (TemporalWrap.read c) true items body ∧
    assemble items = some p ∧ File mode c p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalWrap.Staged.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
        and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass {src header body : String} (cert : TemporalWrap.Staged.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true) (strict : Bool) :
    Pass strict (script strict src) := by
  obtain ⟨c,tree,p,source,ok⟩ := cert
  exact ⟨header,body,c,tree.items,p,congrArg (script strict) bind,comment,tree.source,source,
    constructed strict ok⟩

end JsProof.Test262.TemporalWrapComposition
