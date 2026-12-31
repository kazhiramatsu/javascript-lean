import Test262TemporalInstantBoundsRead

/-!
Read the global var on every path. A rejected neighbor advances the heap by a fresh range error. At the endpoint, evaluate the numeric call before looking up the ISO factory, then pass the two distinct allocations to the helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)
open TemporalBuiltin (ValueSlot)
open TemporalInstantInput (Realm Live)
variable {S : Type} {r : Realm} {w t z : World S} {fn i j k : ObjectId} {n m : Int}
open TemporalInstantInput (Lookup lookup)
open TopLevel (Env)
variable {q : Program} {s : Side} {strict : Bool} {e : Env}

def ReadLimit (strict : Bool) (q : Program) (e : Env) :=
  e.read (.script strict) (key "limit") = some (literal q.entry q.magnitude)

structure Reject (strict : Bool) (q : Program) (s : Side) (e : Env)
    (r : Realm) (w t : World S) : Prop where
  target : Lookup strict r w q.entry
  binding : ReadLimit strict q e
  arithmetic : adjacent q.entry s q.magnitude = some (endpoint q.entry s (q.magnitude+1))
  range : Steps q.entry (endpoint q.entry s (q.magnitude+1)) (.abrupt .range)
  thrown : Caught r w t .range

theorem reject (live : Ready r fn w) (value : ReadLimit strict q e) (h : VerifiedSide q s) :
    ∃ t, Reject strict q s e r w t ∧ w.extendsHeap t := by
  obtain ⟨t,error,ext⟩ := TemporalInstantInput.caught live.realm .range
  exact ⟨t,⟨TemporalInstantInput.lookup strict live.realm _,value,h.arithmetic,h.outside,error⟩,ext⟩

def Allocated (r : Realm) (w : World S) (n : Int) (i : ObjectId) (t : World S) :=
  w.create r.proto (.instant n) = some (i,t) ∧ World.Created w r.proto (.instant n) i t

def Accept (strict : Bool) (q : Program) (s : Side) (e : Env)
    (r : Realm) (fn : ObjectId) (w z : World S) :=
  Lookup strict r w q.entry ∧ ReadLimit strict q e ∧
  Steps q.entry (endpoint q.entry s q.magnitude) (.created (q.atSide s)) ∧
  ∃ i t j u, Allocated r w (q.atSide s) i t ∧
    TemporalAccessor.Lookup strict r.toRealm t (.fromISO .instant (q.iso s)) ∧
    Converted (.fromISO .instant (q.iso s)) (.instant (q.atSide s)) ∧
    Allocated r t (q.atSide s) j u ∧ i ≠ j ∧
    Helper r fn u i j (q.atSide s) z

theorem accept (live : Ready r fn w) (value : ReadLimit strict q e) (h : VerifiedSide q s) :
    ∃ z, Accept strict q s e r fn w z ∧ w.extendsHeap z := by
  have valid : (Payload.instant (q.atSide s)).valid = true := TemporalInstantInput.inside h.inside
  obtain ⟨i,t,first,a⟩ := World.created w r.proto valid
  have wt := a.2.2.2.2.2.2
  have factory := (live.later wt).realm.ns.lookup strict (.fromISO .instant (q.iso s)) rfl
  obtain ⟨j,u,second,b⟩ := World.created t r.proto h.parsed.spec.2
  have wu := World.append wt b.2.2.2.2.2.2
  obtain ⟨z,comp,uz⟩ := helper (live.later wu) ((present a).later b.2.2.2.2.2.2) (present b)
  exact ⟨z,⟨TemporalInstantInput.lookup strict live.realm _,value,h.inside,i,t,j,u,⟨first,a⟩,factory,
    h.parsed,⟨second,b⟩,(present a).distinct b,comp⟩,World.append wu uz⟩

end JsProof.Test262.TemporalInstantBounds
