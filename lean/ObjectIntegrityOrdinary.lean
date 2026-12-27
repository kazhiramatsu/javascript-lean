import ObjectIntegrityTrace

/-! Specialize the effectful algorithms to ordinary objects. The entire
post-heap agrees with the bulk transformation, including all other nodes. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

def ordinary {S : Type} : Ops S where
  prevent h i := do
    let o ← h.node i
    return (.normal true,h.setNode i (close o))
  extensible h i := do
    let o ← h.node i
    return (.normal o.extensible,h)
  keys h i := do
    let o ← h.node i
    return (.normal o.ownKeys,h)
  own h i k := do
    let o ← h.node i
    return (.normal (o.own k),h)
  define h i k fields := do
    let o ← h.node i
    match define o k fields with
    | none => return (.normal false,h)
    | some t => return (.normal true,h.setNode i t)

variable {S : Type} {h : Heap S} {i : ObjectId} {o t orig : Object} {k : Key}
  {level : Level} {d : Descriptor} {ks : List Key}

private theorem overwrite (h : Heap S) (i : ObjectId) (o t : Object) :
    (h.setNode i o).setNode i t = h.setNode i t := by
  unfold Heap.setNode
  dsimp only
  rw [List.set_set]

theorem applied (atSlot : h.node i = some orig) (hit : o.own k = some d)
    (step : Applied o k (patch level d) t) :
    visit ordinary (h.setNode i o) i k (.set level) = some (.normal true,h.setNode i t) := by
  have slot := Heap.node_setNode atSlot o
  have write : ordinary.define (h.setNode i o) i k (patch level d) =
      some (.normal true,h.setNode i t) := by
    dsimp only [ordinary]
    rw [slot]
    dsimp only [Bind.bind,Option.bind]
    rw [define_iff.mpr step]
    dsimp only
    rw [overwrite]
    rfl
  cases level with
  | sealed =>
    change ordinary.define _ _ _ fixed = _ at write
    rw [visit,changeKey,write]
    rfl
  | frozen =>
    have read : ordinary.own (h.setNode i o) i k = some (.normal (some d),h.setNode i o) := by
      dsimp only [ordinary]
      rw [slot]
      dsimp only [Bind.bind,Option.bind]
      rw [hit]
      rfl
    rw [visit,read]
    change changeKey ordinary _ _ _ (patch .frozen d) = _
    rw [changeKey,write]
    rfl

theorem Walk.executes (atSlot : h.node i = some orig) (steps : Walk level o ks t) :
    walk ordinary i (.set level) (h.setNode i o) ks = some (.normal true,h.setNode i t) := by
  induction steps with
  | done => rfl
  | step hit written _ ih =>
    rw [walk,applied atSlot hit written]
    exact ih

theorem run_set (atSlot : h.node i = some o) (uniq : o.Unique) (level : Level) :
    run ordinary h i (.set level) = some (.normal true,h.setNode i (protect level o)) := by
  have first : ordinary.prevent h i = some (.normal true,h.setNode i (close o)) := by
    dsimp only [ordinary]
    rw [atSlot]
    rfl
  have keys : ordinary.keys (h.setNode i (close o)) i =
      some (.normal (close o).ownKeys,h.setNode i (close o)) := by
    dsimp only [ordinary]
    rw [Heap.node_setNode atSlot]
    rfl
  rw [closed_first first keys]
  exact Walk.executes atSlot ((ordinary_iff uniq).mpr rfl)

theorem walk_check (atSlot : h.node i = some o) (level : Level) (keys : List Key) :
    walk ordinary i (.check level) h keys = some (.normal (allKeys level o keys),h) := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    have read : visit ordinary h i k (.check level) = some (.normal (good level o k),h) := by
      rw [visit,good]
      dsimp only [ordinary]
      rw [atSlot]
      dsimp only [Bind.bind,Option.bind]
      cases o.own k <;> rfl
    rw [walk,read,allKeys]
    cases good level o k
    · rfl
    · exact ih

theorem run_check (atSlot : h.node i = some o) (level : Level) :
    run ordinary h i (.check level) = some (.normal (test level o),h) := by
  have initial : beginTask ordinary h i (.check level) = some (.normal (!o.extensible),h) := by
    rw [beginTask]
    dsimp only [ordinary]
    rw [atSlot]
    rfl
  have keys : ordinary.keys h i = some (.normal o.ownKeys,h) := by
    dsimp only [ordinary]
    rw [atSlot]
    rfl
  rw [run,initial,test]
  cases o.extensible with
  | true => rfl
  | false =>
    change after (ordinary.keys h i) _ = _
    rw [keys]
    exact walk_check atSlot level _

theorem set_then_check (atSlot : h.node i = some o) (uniq : o.Unique) (level : Level) :
    ∃ t, Runs ordinary h i (.set level) (.normal true,t) ∧
      Runs ordinary t i (.check level) (.normal true,t) := by
  refine ⟨_,run_iff.mp (run_set atSlot uniq level),run_iff.mp ?_⟩
  rw [run_check (Heap.node_setNode atSlot _),test_after]

end JsProof.Objects.Integrity
