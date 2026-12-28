import Test262TemporalSubclassInvoke

/-!
Each helper invocation has a fresh set of values. Thread the heap
through the complete ordered list, preserving the returned objects
and earlier callback observations even after subsequent allocations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)

variable {S : Type}

inductive Runs (s : Bool) (r : Realm) (p : Program) (b : Option Payload) (y : ResultValue) :
    List Trial → World S → World S → List ObjectId → Prop where
  | nil {w} : Runs s r p b y [] w w []
  | step {w c z receiver i t cs u ids} : Entered w r p c b z receiver → Returned s r p c y z receiver i t →
      Runs s r p b y cs t u ids → Runs s r p b y (c::cs) w u (i::ids)

variable {w u z t : World S} {r : Realm} {p : Program} {c : Trial}
  {b : Option Payload} {y : ResultValue} {i : ObjectId} {s : Bool}
  {cs : List Trial} {ids : List ObjectId} {receiver : V}

theorem run (s : Bool) (good : Computed p b y) (sep : Separate p.request)
    (cs : List Trial) (live : Live r p.request w) :
    ∃ u ids, Runs s r p b y cs w u ids := by
  induction cs generalizing w with
  | nil => exact ⟨w,[],.nil⟩
  | cons c rest ih =>
    obtain ⟨z,x,a⟩ := enter c good live sep
    obtain ⟨i,t,d⟩ := returnValue s good live a
    have next := live.preserved (World.append a.keeps d.result.sameState.2)
    obtain ⟨u,ids,h⟩ := ih next
    exact ⟨_,_,.step a d h⟩

theorem Runs.frame (h : Runs s r p b y cs w u ids) :
    w.extendsHeap u ∧ ids.length = cs.length := by
  induction h with
  | nil => exact ⟨World.unchanged _,rfl⟩
  | step a d _ ih =>
    exact ⟨World.append a.keeps (World.append d.result.sameState.2 ih.1),congrArg Nat.succ ih.2⟩

theorem beforeFresh (ext : w.extendsHeap u) (fresh : u.heap.node i = none) : w.heap.node i = none := by
  cases initial : w.heap.node i with
  | none => rfl
  | some o =>
    have bad := (ext.2 _ _ initial).1
    rw [fresh] at bad
    cases bad

theorem Runs.results (h : Runs s r p b y cs w u ids) :
    ∀ i ∈ ids, w.heap.node i = none ∧
      u.heap.node i = some {prototype := some r.parent} ∧ u.internal i = some y.payload := by
  induction h with
  | nil => intro i mem; cases mem
  | step a d tail ih =>
    intro i mem
    cases mem with
    | head =>
      have obj := d.result.createdObject
      obtain ⟨node,slot⟩ := tail.frame.1.2 _ _ obj.2.2.1
      exact ⟨beforeFresh a.keeps obj.2.1,node,slot.trans obj.2.2.2.1⟩
    | tail _ mem =>
      obtain ⟨fresh,node,slot⟩ := ih i mem
      exact ⟨beforeFresh (World.append a.keeps d.result.sameState.2) fresh,node,slot⟩

theorem Runs.distinct (h : Runs s r p b y cs w u ids) : ids.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | step a d tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro mem
    have fresh := (tail.results _ mem).1
    rw [d.result.createdObject.2.2.1] at fresh
    cases fresh

def Counted (s : Bool) (r : Realm) (p : Program) (c : Trial)
    (b : Option Payload) (y : ResultValue) (w : World Nat) : Prop :=
  ∃ z receiver i t, Entered w r p c b z receiver ∧ Returned s r p c y z receiver i t ∧
    z.heap.extra = c.count ∧ t.heap.extra = c.count

theorem counted (s : Bool) (c : Trial) (good : Computed p b y) (sep : Separate p.request)
    (h : World Nat) (init : h.heap.extra = c.count) (live : Live r p.request h) :
    Counted s r p c b y h := by
  obtain ⟨_,_,a⟩ := enter c good live sep
  obtain ⟨_,_,d⟩ := returnValue s good live a
  have before := a.keeps.1.trans init
  exact ⟨_,_,_,_,a,d,before,d.unchanged.trans before⟩

end JsProof.Test262.TemporalSubclass
