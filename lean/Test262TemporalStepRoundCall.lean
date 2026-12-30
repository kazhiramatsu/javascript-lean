import Test262TemporalStepRoundInput

/-!
Allocate the options bag after method resolution. Brand checking and
the ordered Get operations see the new object, including any explicit
undefined. The returned instance receives its own initialized slot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)
open TemporalRoundUnits (Context)

inductive ReadOrder (w : World S) (j : ObjectId) (b : Bag) : List Options.Step → Prop where
  | validate : ReadOrder w j b [.validate .smallestUnit g]
  | read : Seen w j b f → ReadOrder w j b rest → ReadOrder w j b (.get f :: rest)

variable {S : Type} {r : Realm} {fn i j k : ObjectId} {w t z : World S}
  {p : Point} {y : Payload} {x : Row} {n : Option Number} {helpers : Bool}

theorem ordered (ok : Checked helpers p x n y)
    (clean : Pristine r fn w) (node : w.heap.node j = some ((x.args.bag n).object r fn)) :
    ∃ steps, Options.readOrder .round p.payload.family = some steps ∧
      ReadOrder w j (x.args.bag n) steps := by
  obtain ⟨s,k,_,_,rounded⟩ := ok.rounded.accepted
  have get := TemporalPrecision.visible (b := x.args.bag n) clean node
  generalize p.payload = v at rounded ⊢
  cases rounded <;> refine ⟨_,rfl,?_⟩ <;>
    repeat' first
      | exact .validate
      | refine .read (get _) ?_

def Named (strict : Bool) (k : ObjectId) : Option String → Prop
  | none => True
  | some name => Bound strict name (.object k)

structure Call (helpers strict : Bool) (r : Realm) (fn : ObjectId) (p : Point)
    (i : ObjectId) (x : Row) (w z : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  method : MemberLookup r p.site w i
  result : ∃ n j t y k,
    Added w ((x.args.bag n).object r fn) j t ∧ w.extendsHeap t ∧
    Enters p.site t i [.object j] ∧ t.internal i = some p.payload ∧
    (∃ steps, Options.readOrder .round p.payload.family = some steps ∧
      ReadOrder t j (x.args.bag n) steps) ∧
    Checked helpers p x n y ∧ Created r t ⟨y,p.offset⟩ k z ∧
    Named strict k x.binding ∧ Held r z ⟨y,p.offset⟩ k ∧ Matches y x.target

theorem invoke (strict : Bool) (ctx : Context r fn p i w)
    (ok : test helpers p x = true) :
    ∃ z, Call helpers strict r fn p i x w z ∧ w.extendsHeap z := by
  obtain ⟨n,y,row⟩ := tested ok
  obtain ⟨fresh,node,slot,wt⟩ := World.push_state w ((x.args.bag n).object r fn) none
  have seen := ordered row (ctx.clean.more wt) node
  obtain ⟨k,z,made,held,tz⟩ := TemporalRound.create r (p := ⟨y,p.offset⟩) row.rounded.valid
    (w := w.push ((x.args.bag n).object r fn) none)
  have named : Named strict k x.binding := by
    cases x.binding with
    | none => trivial
    | some _ => exact bound _ _ _
  exact ⟨z,⟨ctx.live.resolved strict,ctx.live.callable,
    TemporalInvalid.Ready.method ctx.input.ready ctx.live rfl,
    ⟨_,_,_,_,_,⟨fresh,⟨rfl,rfl⟩,node,slot⟩,wt,
      TemporalInvalid.enters (ctx.input.more wt).ready _,(ctx.input.more wt).slot,
      seen,row,made,named,held,row.assertion⟩⟩,World.append wt tz⟩

end JsProof.Test262.TemporalStepRound
