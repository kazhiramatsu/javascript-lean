import Test262TemporalMonthOverflowRead

/-!
Resolve Duration.prototype.negated in the receiver's heap, require the brand and allocate a fresh result. The original duration remains available after the call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthOverflow
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.MonthOverflow (Fails fails failed)
open TemporalTypes (negateDuration CreatedDuration createDuration)
open TemporalInvalid (Realm Site Ready New)
open TemporalShiftError (Env Context Held Defined make site admitted)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {r : Realm} {w u t z m : World S} {e : Env}
  {f : Family} {i j k h fn : ObjectId} {strict sub : Bool}
  {x y : Input} {v : Payload} {d : Duration}
variable {p : Program} {n : String}

structure Live (e : Env) (fn : ObjectId) (f : Family) (w : World S) : Prop where
  dates : Context e f w
  method : TemporalBuiltin.ValueSlot w.heap (e.base.prototype .duration) "negated" fn
  callable : e.base.calls fn = true

theorem Live.keep (live : Live e fn f w) (ext : w.extendsHeap t) : Live e fn f t :=
  ⟨live.dates.keep ext,TemporalBrand.keeps ext live.method,live.callable⟩

open TemporalShiftError (exampleEnv world) in
theorem witness (a : admitted f = true) : Live exampleEnv 12 f (world f) :=
  ⟨TemporalShiftError.possible a,⟨_,rfl,Object.own_put _ _ _⟩,rfl⟩

structure Stored (r : Realm) (w : World S) (i : ObjectId) (d : Duration) : Prop where
  ready : Ready r w .duration i
  slot : w.internal i = some (.duration d)
  valid : d.valid = true

theorem Stored.keep (stored : Stored r w i d) (ext : w.extendsHeap t) : Stored r t i d := by
  obtain ⟨_,_,_,_,node⟩ := stored.ready
  exact ⟨stored.ready.preserved ext,(ext.2 _ _ node).2.trans stored.slot,stored.valid⟩

structure Initialized (strict : Bool) (e : Env) (p : Program) (d : Duration)
    (w : World S) (i : ObjectId) (t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap e.base.root e.duration (.ctor "Duration")
  input : p.input.evaluate = some (.duration d)
  created : New e.base w p.input i t
  assigned : Bound strict p.amount (.object i)
  result : Stored e.base t i d
  ext : w.extendsHeap t

theorem init (ctx : Context e f w) (strict : Bool) (ok : p.input.evaluate = some (.duration d)) :
    ∃ i t, Initialized strict e p d w i t := by
  obtain ⟨i,t,made,held,ext⟩ := make e w ok
  exact ⟨i,t,ctx.operand strict,ok,made,bound _ _ _,
    ⟨held.ready,held.stored _ ok,(TemporalConstruct.valid ok).2.2.2⟩,ext⟩

structure Negated (strict : Bool) (e : Env) (fn : ObjectId) (d : Duration)
    (w : World S) (i j : ObjectId) (t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap e.base.root fn (.method "Duration" true "negated")
  lookup : ∀ call, Get call w.heap i (key "negated") (.object i) 2 (.normal (.object fn),w.heap)
  callable : e.base.calls fn = true
  entered : ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
    Objects.Temporal.enter w.slots (.require .duration) (.object i) [] w.heap next =
      next i [] w.heap
  fresh : i ≠ j
  created : CreatedDuration e.base w (negateDuration d) j t
  result : Stored e.base t j (negateDuration d)
  kept : Stored e.base t i d
  ext : w.extendsHeap t

theorem negate (strict : Bool) (live : Live e fn f w) (old : Stored e.base w i d)
    (valid : (negateDuration d).valid = true) :
    ∃ j t, Negated strict e fn d w i j t := by
  obtain ⟨j,t,made,ext⟩ := createDuration e.base w valid
  obtain ⟨_,_,_,_,node⟩ := old.ready
  have fresh := made.state.2.1
  have held : Stored e.base t j (negateDuration d) :=
    ⟨⟨_,made.state.2.2.2.1,rfl,made.state.1,made.state.2.2.1⟩,made.state.2.2.2.1,valid⟩
  refine ⟨_,_,TemporalBuiltin.resolved strict (.member live.dates.ctor live.dates.prototype live.method),
    ?_,live.callable,accepted old.ready.branded _ _,?_,made,held,old.keep ext,ext⟩
  · intro call
    obtain ⟨o,h,own⟩ := live.method
    exact ⟨_,Search.parent node rfl rfl (.own h own),Objects.Read.data⟩
  · intro eq
    rw [← eq,node] at fresh
    contradiction

end JsProof.Test262.TemporalMonthOverflow
