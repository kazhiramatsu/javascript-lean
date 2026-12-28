import Test262TemporalIncrementRealm

/-!
Connect the concrete option reads to the numeric range rule and the fresh RangeError caught in the invoking realm. A failed conversion of the receiver or the other operand cannot discharge this relation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}
variable {ids : Ids} {e : Expr} {strict : Bool}

/-- Undefined relativeTo yields no record component. An initialized
PlainDate is retained by identity without conversion through a string. -/
inductive Relative (r : Realm) (w : World S) : Objects.Value → Option ObjectId → Prop where
  | omitted : Relative r w .undef none
  | plainDate {d : ObjectId} : Ready r w .date d → Relative r w (.object d) (some d)

theorem Relative.stable (h : Relative r w v a) (e : w.extendsHeap t) : Relative r t v a := by
  cases h with
  | omitted => exact .omitted
  | plainDate date => exact .plainDate (date.preserved e)

/-- Only the prefix ending at the abrupt option is observable. Each
constructor consumes exactly one Get and starts the next on that same heap. -/
inductive Reads (r : Realm) (w : World S) (j : ObjectId) (x : Number) : List Options.Field → Prop where
  | increment : Fetch w j .roundingIncrement (.primitive (.number x)) →
      Increment.Evaluates (some x) none → Reads r w j x [.roundingIncrement]
  | largest {ks} : Fetch w j .largestUnit .undef → Reads r w j x ks →
      Reads r w j x (.largestUnit :: ks)
  | relativeTo {value plain ks} : Fetch w j .relativeTo value → Relative r w value plain →
      Reads r w j x ks → Reads r w j x (.relativeTo :: ks)

theorem Reads.invalid {ks} (h : Reads r w j x ks) :
    Fetch w j .roundingIncrement (.primitive (.number x)) ∧
    Increment.Evaluates (some x) none := by
  induction h with
  | increment seen err => exact ⟨seen,err⟩
  | largest _ _ ih | relativeTo _ _ _ ih => exact ih

theorem reads (pre : Context r w p ids)
    (node : w.heap.node j = some (bag r p.layout ids.date x))
    (bad : Increment.Evaluates (some x) none) : Reads r w j x p.reads := by
  obtain ⟨largest,rel,inc⟩ := lookup pre.clean node
  have last : Reads r w j x [.roundingIncrement] := .increment inc bad
  unfold Program.reads
  split
  · exact .largest largest last
  · split
    · have table := pre.options
      cases shape : p.layout with
      | direct | smallest =>
        rw [shape] at rel
        exact .largest largest (.relativeTo rel .omitted last)
      | spread =>
        rw [shape] at rel table
        exact .largest largest (.relativeTo rel (.plainDate table.2.2) last)
    · exact last

def args (p : Program) (ids : Ids) (j : ObjectId) : List Objects.Value :=
  if p.kind = .difference then [.object ids.other,.object j] else [.object j]

structure Attempt (strict : Bool) (r : Realm) (p : Program) (ids : Ids) (e : Expr) (x : Number)
    (w u v t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  property : TemporalInvalid.MemberLookup r p.site w ids.receiver
  options : Literal r p.layout ids.source ids.date e x w u
  enter : TemporalInvalid.Enters p.site u ids.receiver (args p ids w.heap.nodes.length)
  convert : Convert r p ids u v
  order : Options.readOrder p.kind p.site.family = some (p.reads.map Options.Step.get ++ p.rest)
  observed : Reads r v w.heap.nodes.length x p.reads
  caught : TemporalInvalid.Caught r v t

def Invoke (strict : Bool) (r : Realm) (p : Program) (ids : Ids) (e : Expr)
    (w t : World S) : Prop :=
  ∃ x u v, Attempt strict r p ids e x w u v t

theorem invoke (strict : Bool) (pre : Context r w p ids) (ok : Checked p) (bad : fails e = true) :
    ∃ t, Invoke strict r p ids e w t ∧ w.extendsHeap t := by
  obtain ⟨x,val,err⟩ := fails_iff.mp bad
  obtain ⟨u,obj,wu⟩ := literal pre.options val
  have entered := pre.preserved wu
  obtain ⟨v,convert,uv⟩ := converted entered
  have after := entered.preserved uv
  have seen := reads after (uv.2 _ _ obj.result).1 err
  obtain ⟨t,caught,vt⟩ := TemporalInvalid.caught after.live
  exact ⟨t,⟨x,u,v,pre.live.resolved strict,pre.live.callable,
    pre.receiver.method pre.live ok.prototype,obj,TemporalInvalid.enters entered.receiver _,
    convert,ok.order,seen,caught⟩,World.append wu (World.append uv vt)⟩

theorem Invoke.fails {e} (h : Invoke strict r p ids e w t) : TemporalIncrement.fails e = true := by
  obtain ⟨x,u,v,attempt⟩ := h
  obtain ⟨_,_,val,_⟩ := attempt.options.evaluated
  exact fails_iff.mpr ⟨x,val,attempt.observed.invalid.2⟩

end JsProof.Test262.TemporalIncrement
