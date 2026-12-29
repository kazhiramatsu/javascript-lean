import Test262TemporalWrapExecution

/-!
A verified script has a nonempty sequence of blocks. Its proof includes a
concrete initial realm and works for every host satisfying the same
built-in and iterator contracts. The kernel checks the original source,
including comments between blocks, before accepting any execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBuiltin (Target listed)
open TemporalDistance.Example (world realm)
open TemporalMatrix (available)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}

variable {p : Bool × List Block}

def Realized (strict : Bool) (c : Context) (p : Bool × List Block) (r : Host)
    (w : World S) (a : Calendars) (target : Object) :=
  ∃ e u l t b, Prelude strict p.1 r c target w a e u l ∧
    Runs strict r c e p.2 u l t b ∧ Extension w a t b ∧ State r.prior c (initial p.1) e t b

theorem realized (strict : Bool) (ok : verify c p) (live : Ready r c.p w)
    (a : Calendars) (target : Object) : Realized strict c p r w a target := by
  obtain ⟨e,u,l,intro,ex,state,root⟩ := prepare (c := c) strict p.1 live target a
  obtain ⟨t,b,steps,post⟩ := runAll strict (live.keep ex.kept) state root
    (Bool.and_eq_true_iff.mp ok).2
  exact ⟨e,u,l,t,b,intro,steps,ex.trans post,state.extend post⟩

structure Verified (strict : Bool) (c : Context) (p : Bool × List Block) : Prop where
  duration : (Target.ctor "Duration").Listed
  fromDate : c.p.factory.Listed
  method : (Target.method c.p.kind.family.name true (TemporalDistance.method c.sub)).Listed
  exercised : (!p.2.isEmpty) = true
  concrete : Realized strict c p realm (world c.p) (fun _ => none) {}
  universal : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars) (target : Object),
    Ready r c.p w → Realized strict c p r w a target

theorem verified (strict : Bool) (ok : verify c p) : Verified strict c p :=
  ⟨listed rfl,listed (TemporalMerge.known c.p.kind).1,TemporalDistance.known c.p c.sub,
    (Bool.and_eq_true_iff.mp ok).1,realized strict ok (available _) _ _,
    fun _ _ _ a target live => realized strict ok live a target⟩

namespace Staged

def accepted (c : Context) (opt : Bool) (qs : List Block) := qs.all (Block.check c opt)

theorem append (c : Context) (opt : Bool) (a b : List Block) (h : accepted c opt a)
    (k : accepted c opt b) : accepted c opt (a ++ b) := by
  unfold accepted at *
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem finish (c : Context) (p : Bool × List Block) (ne : (!p.2.isEmpty) = true)
    (h : accepted c p.1 p.2) : verify c p := Bool.and_eq_true_iff.mpr ⟨ne,h⟩

inductive Certificate (body : String) : Prop where
  | mk (ctx : Context) (tree : IteratorFragments.Chunk (read ctx) true body)
      (program : Bool × List Block) (assembled : assemble tree.items = some program)
      (accepted : verify ctx program = true) : Certificate body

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

end JsProof.Test262.TemporalWrap
