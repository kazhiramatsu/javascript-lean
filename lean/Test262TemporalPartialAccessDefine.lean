import Test262TemporalPartialAccessFrame

/-!
Two ordinary DefineOwnProperty operations install getter-only
descriptors on the initialized object. Public reads would invoke
the corresponding closure. IsPartialTemporalObject rejects it
for arbitrary getter effects, solely from the original slot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

def names := [key "calendar",key "timeZone"]

def WouldRead (w : World S) (i : ObjectId) (k : Key) :=
  ∃ g, w.heap.node g = some {} ∧
    ∀ call, Get call w.heap i k (.object i) 2 (call g (.object i) [] w.heap)

structure Configured (ks : List Key) (r : Realm) (w : World S) (f : Family) (i : ObjectId) (t : World S) : Prop where
  update : ∃ o u, Fast.Installed ks {prototype := some (r.prototype f)} w o u ∧
    t = replace u i o
  object : ∃ o, t.heap.node i = some o ∧ o.prototype = some (r.prototype f)
  getter : ∀ k ∈ ks, WouldRead t i k
  original : ∃ x, t.internal i = some x ∧ x.family = f ∧ x.valid = true
  frame : Outside w i t

theorem configure (known : Ready r w f i) {ks : List Key} (unique : ks.Nodup) :
    ∃ t, Configured ks r w f i t := by
  obtain ⟨x,slot,tag,valid,old⟩ := known
  let blank : Object := {prototype := some (r.prototype f)}
  obtain ⟨o,u,d⟩ := Fast.install w (ks := ks) (o := blank) rfl
    unique (fun _ _ => rfl)
  have present := (d.heap.2 _ _ old).1
  have frame := replaced d.heap i o
  have node : (replace u i o).heap.node i = some o := Heap.node_setNode present _
  refine ⟨_,⟨_,_,d,rfl⟩,⟨_,node,d.proto⟩,?_,⟨x,(frame.slots i _ old).trans slot,tag,valid⟩,frame⟩
  intro k mem
  obtain ⟨g,hit,none,field⟩ := d.complete k mem
  have different : g ≠ i := by
    intro same
    subst g
    have orig := (d.heap.2 _ _ old).2.trans slot
    rw [none] at orig
    cases orig
  exact ⟨g,(Heap.node_setNode_other u.heap different o).trans hit,
    fun _ => ⟨_,Search.own node field,Objects.Read.getter⟩⟩

abbrev Changed (r : Realm) (w : World S) (f : Family) (i : ObjectId) (t : World S) :=
  Configured names r w f i t

theorem define (known : Ready r w f i) : ∃ t, Changed r w f i t :=
  configure known (ks := names) (by decide)

theorem Changed.reject (h : Changed r w f i t) (no : excluded f = true) :
    TemporalPartial.Rejected .dateTime t (.object i) := by
  obtain ⟨x,slot,rfl,_⟩ := h.original
  exact .early fun get _ => Partial.branded slot no get

end JsProof.Test262.TemporalPartialAccess
