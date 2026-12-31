import Test262DateInstantEdgeDeclarations

/-! Exact epoch observations and the separate ZonedDateTime allocation.
Rendering uses the UTC calendar conversion with its inverse ISO parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

def instant (ds : Decls) (k : String) : Option Int :=
  (lookup k ds).bind fun d => match d with
    | .date n => some (Dates.Instant.ns n)
    | .instant n => some n
    | _ => none

def amount (ds : Decls) (k : String) : Option Int :=
  (lookup k ds).bind fun d => match d with
    | .duration n => some n
    | _ => none

variable {s t : Store} {ds : Decls} {ids : Ids} {k : String} {n : Int} {i : ObjectId}

theorem Bindings.instantAt (env : Bindings s ds ids) (ok : instant ds k = some n) :
    Holds s (ids k) (.instant n) := by
  obtain ⟨d,found,eq⟩ := Assign.bind_some_iff.mp ok
  have h := env k d found
  cases d <;> cases eq <;> exact h

theorem Bindings.amountAt (env : Bindings s ds ids) (ok : amount ds k = some n) :
    Holds s (ids k) (.duration (InstantShift.duration n)) := by
  obtain ⟨d,found,eq⟩ := Assign.bind_some_iff.mp ok
  have h := env k d found
  cases d <;> cases eq <;> exact h

def Method (s : Store) (i : ObjectId) (name : String) (fn : ObjectId) :=
  family.calls fn = true ∧ s.time.heap.node fn = some methodObject ∧
    ∀ call, Get call s.time.heap i (key name) (.object i) 2 (.normal (.object fn),s.time.heap)

structure ZonedText (s : Store) (i : ObjectId) (n : Int) (txt : Text) (t : Store) : Prop where
  inst : Holds s i (.instant n)
  receiver : Method s i "toZonedDateTimeISO" 19
  inUTC : ∃ j, Created s (.zonedUTC n) j t ∧ Method t j "toString" 24 ∧
    Holds t j (.zonedUTC n)
  display : InstantShift.Rendered n txt
  preserves : Extends s t

theorem zonedText (live : Active s) (h : Holds s i (.instant n))
    {txt} (ok : InstantShift.rendering n = some txt) :
    ∃ t, ZonedText s i n txt t := by
  obtain ⟨j,t,created⟩ := allocate s (x:=.zonedUTC n) h.valid
  have after := live.keep created.preserves
  exact ⟨t,h,⟨rfl,live.methods _ (.inl (by decide)),fun _ =>
    ⟨_,Search.parent h.node rfl rfl (.own live.prototype rfl),.data⟩⟩,
    ⟨j,created,⟨rfl,after.methods _ (.inr (.inr rfl)),fun _ =>
      ⟨_,Search.parent created.holds.node rfl rfl (.own after.zoned rfl),.data⟩⟩,created.holds⟩,
    InstantShift.rendered ok,created.preserves⟩

end JsProof.Test262.DateInstantEdge
