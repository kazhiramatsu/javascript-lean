import Test262TemporalEarlyFieldsFailure

/-!
Each failure allocates a RangeError whose constructor is read through its prototype. Run the next arrow only after that check. The error identifiers are distinct, initially absent, and still present in the final heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEarlyFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Caught)
open TemporalTypes (Part Bag Stored Clean Access Seen)
variable {S T : Type} {w t u z : World S} {i j : ObjectId} {f : Family}
variable {r : Realm} {strict : Bool} {xs : Bag} {ks : List Part}

structure Raised (r : Realm) (t : World S) (j : ObjectId) (u : World S) : Prop where
  result : TemporalInvalid.raiseRange r t = (.throwValue (.object j),u)
  fresh : t.heap.node j = none
  object : u.heap.node j = some (TemporalInvalid.rangeObject r)
  ordinary : u.internal j = none
  actual : ∀ call, Get call u.heap j (key "constructor") (.object j) 2
    (.normal (.object r.rangeCtor),u.heap)

structure Attempt (strict : Bool) (r : Realm) (f : Family) (w : World S) (xs : Bag)
    (i : ObjectId) (t : World S) (j : ObjectId) (u : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site f).target
  input : TemporalTypes.Made r w xs i t
  before : w.extendsHeap t
  abrupt : Failed t i xs (TemporalTypes.order false f)
  catches : Raised r t j u
  after : t.extendsHeap u

theorem attempt (strict : Bool) (live : Live r (site f) w) (clean : Clean r w)
    (ok : bad f xs = true) : ∃ i t j u, Attempt strict r f w xs i t j u := by
  obtain ⟨i,t,made,stored,wt⟩ := TemporalTypes.made r w xs
  obtain ⟨u,⟨j,thrown,fresh,node,slot,read⟩,tu⟩ := TemporalInvalid.caught (live.preserved wt)
  exact ⟨_,_,_,_,live.resolved strict,made,wt,failed stored (clean.preserved wt) ok,
    ⟨thrown,fresh,node,slot,read⟩,tu⟩

inductive Trace (strict : Bool) (r : Realm) (f : Family) :
    World S → List Bag → List ObjectId → World S → Prop where
  | nil {w : _} : Trace strict r f w [] [] w
  | cons {w xs i t j u more rest z : _} : Attempt strict r f w xs i t j u →
      Trace strict r f u more rest z → Trace strict r f w (xs::more) (j::rest) z

variable {samples : List Bag} {errors : List ObjectId}

theorem run (strict : Bool) (live : Live r (site f) w) (clean : Clean r w)
    (ok : samples.all (bad f) = true) :
    ∃ errors z, Trace strict r f w samples errors z := by
  induction samples generalizing w with
  | nil => exact ⟨_,_,.nil⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,_,_,_,trial⟩ := attempt strict live clean ok.1
    have ext := World.append trial.before trial.after
    obtain ⟨_,_,later⟩ := ih (live.preserved ext) (clean.preserved ext) ok.2
    exact ⟨_,_,.cons trial later⟩

theorem Trace.summary (h : Trace strict r f w samples errors z) :
    w.extendsHeap z ∧ errors.length = samples.length ∧ errors.Nodup ∧
    ∀ j ∈ errors, w.heap.node j = none ∧ z.heap.node j = some (TemporalInvalid.rangeObject r) := by
  induction h with
  | nil => exact ⟨World.unchanged _,rfl,.nil,fun _ m => by cases m⟩
  | @cons w xs i t j u more rest z one _ ih =>
    obtain ⟨ext,len,unique,all⟩ := ih
    have wu := World.append one.before one.after
    have vacant : ∀ (v : World S) k, w.extendsHeap v → v.heap.node k = none → w.heap.node k = none := by
      intro v k keep missing
      cases eq : w.heap.node k with
      | none => rfl
      | some o => rw [(keep.2 _ _ eq).1] at missing; cases missing
    refine ⟨World.append wu ext,congrArg Nat.succ len,List.nodup_cons.mpr ⟨?_,unique⟩,?_⟩
    · intro mem
      have no := (all j mem).1
      rw [one.catches.object] at no
      cases no
    · intro k mem
      cases mem with
      | head => exact ⟨vacant t j one.before one.catches.fresh,(ext.2 _ _ one.catches.object).1⟩
      | tail _ hit => exact ⟨vacant u k wu (all _ hit).1,(all _ hit).2⟩

end JsProof.Test262.TemporalEarlyFields
