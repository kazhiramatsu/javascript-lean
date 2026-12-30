import Test262TemporalIntervalExecution

/-!
Certify the complete text by joining checked fragments at line breaks. Each duration calculation starts with the state produced by the preceding fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)

namespace Staged

structure Segment (c : Context) (st : Store) (xs : List Action) (last : Store) : Prop where
  runOK : run c st xs = some last

theorem join (c : Context) (st middle last : Store) (xs ys : List Action)
    (first : Segment c st xs middle) (second : Segment c middle ys last) :
    Segment c st (xs ++ ys) last := by
  obtain ⟨first⟩ := first
  constructor
  induction xs generalizing st with
  | nil =>
    cases first
    exact second.runOK
  | cons x xs ih =>
    rw [run] at first
    obtain ⟨n,step,rest⟩ := Shift.unpack first
    rw [List.cons_append,run,step]
    exact ih n rest

theorem finish (c : Context) (xs : List Action) (last : Store)
    (separate : separated xs) (part : Segment c {} xs last) (checked : last.tested) :
    verify c xs := by
  unfold verify
  rw [part.runOK]
  exact Bool.and_eq_true_iff.mpr ⟨separate,checked⟩

structure Certificate (body : String) where
  ctx : Context
  tree : IteratorFragments.Chunk (read ctx) true body
  accepted : verify ctx tree.items

def Pass (mode : Bool) (effective : String) :=
  ∃ header body c items, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (read c) true items body ∧ Verified mode c items

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) bind,comment,cert.tree.source,verified strict cert.accepted⟩

end Staged

end JsProof.Test262.TemporalInterval
