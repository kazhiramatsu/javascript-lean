import Test262IteratorInvalidInnerRun

/-! The literal array is iterated in order. Its private cursor
survives each body and the next indexed step uses the updated heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInvalidInner
open Objects Iteration
open IteratorTrace (Memory Cell arrayProto root valuesFn)
open GeneratorMeta (V guarded)
open IteratorResult (doneKey valueKey)

def layout : Indexed.Layout := ⟨root,arrayProto⟩
abbrev World := Indexed.World Cell

def walk (s : Spec) (cls : ObjectId) (w : World) : List V → Option Memory
  | [] => do
    let (j,t) ← Indexed.next (Indexed.plain layout) w
    guard (decide (Indexed.read t.heap j doneKey = some (.primitive (.flag true))))
    return t.heap
  | v::vs => do
    let (j,t) ← Indexed.next (Indexed.plain layout) w
    guard (decide (Indexed.read t.heap j doneKey = some (.primitive (.flag false))))
    guard (decide (Indexed.read t.heap j valueKey = some v))
    let u ← runOne s cls t.heap v
    walk s cls {t with heap := u} vs

inductive Walk (s : Spec) (cls : ObjectId) : World → List V → Memory → Prop where
  | stop : Indexed.Step (Indexed.plain layout) w (j,t) →
    Indexed.read t.heap j doneKey = some (.primitive (.flag true)) → Walk s cls w [] t.heap
  | more : Indexed.Step (Indexed.plain layout) w (j,t) →
    Indexed.read t.heap j doneKey = some (.primitive (.flag false)) →
    Indexed.read t.heap j valueKey = some v → Checked s cls t.heap v u →
    Walk s cls {t with heap := u} vs z → Walk s cls w (v::vs) z

theorem walked {s cls w xs z} (ok : walk s cls w xs = some z) : Walk s cls w xs z := by
  induction xs generalizing w with
  | nil =>
    rw [walk] at ok
    obtain ⟨⟨j,t⟩,stepped,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,done_,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .stop (Indexed.step_iff.mp stepped) (of_decide_eq_true (guarded done_))
  | cons v vs ih =>
    rw [walk] at ok
    obtain ⟨⟨j,t⟩,stepped,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,notDone,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
    exact .more (Indexed.step_iff.mp stepped) (of_decide_eq_true (guarded notDone))
      (of_decide_eq_true (guarded got)) (checked ran) (ih rest)

def run (p : Program) : Option Memory := do
  let (cls,h) ← IteratorLazy.declare makeInvalid.2 (some p.spec.field)
  let (vs,t) ← items h 0 p.values
  let o ← Arrays.literal (some arrayProto) (vs.map some)
  let (i,u) := t.allocate o
  guard (decide (Indexed.read u i slot = some (.object valuesFn)))
  walk p.spec cls (Indexed.start u i .value) vs

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ cls h vs t o i u z, IteratorLazy.Declared makeInvalid.2 (some p.spec.field) cls h ∧
    Items h 0 p.values vs t ∧ Arrays.literal (some arrayProto) (vs.map some) = some o ∧
    t.allocate o = (i,u) ∧ (∀ ops : Calls Cell, Get ops u i slot (.object i) u.nodes.length
      (.normal (.object valuesFn),u)) ∧ Walk p.spec cls (Indexed.start u i .value) vs z

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some z =>
    unfold run at hit
    obtain ⟨⟨cls,h⟩,declared,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨vs,t⟩,values,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨o,array,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,found,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨cls,h,vs,t,o,_,_,z,IteratorLazy.declared declared,made values,array,rfl,
      Indexed.get_data (of_decide_eq_true (guarded found)),walked ran⟩

end JsProof.Test262.IteratorInvalidInner
