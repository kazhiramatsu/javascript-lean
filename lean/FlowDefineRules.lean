import FlowTransfer

/-!
The two definition passes use the exact Test262 relations Applies and
Writes. The field traversal admits dynamic getters. Each normal step
passes its own heap to the next field, while every abrupt step stops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Defs
open Objects (Completion Descriptor Search Found)
open Objects.Properties (Fields Field Entries)

def exitOf : Objects.Completion Val → Reply
  | .normal v => .ok v
  | .typeError => .error .typeError
  | .throwValue v => .error (.throwValue v)

variable {sys : Machine} {m : Module} {s t u : World} {i j : Nat} {k : Key}
  {f : Field} {d : Fields} {out : Reply} {ds : Entries}
  {op : Heap → Option (Objects.Outcome Slots Val)}

theorem runHeap_iff :
    Runs sys (runHeap op) s out t ↔
      ∃ r h, op s.heap = some (r,h) ∧ out = exitOf r ∧ t = {s with heap := h} := by
  rw [runHeap,Runs.read_iff]
  cases answer : op s.heap with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some pair =>
    obtain ⟨r,h⟩ := pair
    constructor
    · intro ran
      refine ⟨r,h,rfl,?_⟩
      cases r <;> cases ran <;> rename_i done <;> cases done <;> exact ⟨rfl,rfl⟩
    · rintro ⟨_,_,eq,rfl,rfl⟩
      cases eq
      cases r <;> exact .write .done

theorem install_iff (supported : (decide (i = 0) && Act.hiddenRootKey k || Module.opaqueFunction m s.heap i) = false)
    (plain : isArray s.heap i = false) (regular : Proxy.exotic s.heap i = false) :
    Runs sys (install m i k d) s out t ↔
      ∃ r h, Objects.Properties.Applies .object s.heap i k d (r,h) ∧
        out = exitOf r ∧ t = {s with heap := h} := by
  rw [install,Runs.read_iff,regular,supported]
  simp only [Bool.false_eq_true,↓reduceIte,plain,runHeap_iff]
  constructor
  · rintro ⟨r,h,hit,same,state⟩
    exact ⟨r,h,Objects.Properties.applyOne_iff.mp hit,same,state⟩
  · rintro ⟨r,h,hit,same,state⟩
    exact ⟨r,h,Objects.Properties.applyOne_iff.mpr hit,same,state⟩

theorem commit_iff (supported : (decide (i = 0) || Module.opaqueFunction m s.heap i) = false)
    (plain : isArray s.heap i = false) (regular : Proxy.exotic s.heap i = false) :
    Runs sys (commit m i ds) s out t ↔
      ∃ r h, Objects.Properties.Writes i s.heap ds (r,h) ∧
        out = exitOf r ∧ t = {s with heap := h} := by
  rw [commit,Runs.read_iff,regular,supported]
  simp only [Bool.false_eq_true,↓reduceIte,plain,runHeap_iff]
  constructor
  · rintro ⟨r,h,hit,same,state⟩
    exact ⟨r,h,Objects.Properties.commit_iff.mp hit,same,state⟩
  · rintro ⟨r,h,hit,same,state⟩
    exact ⟨r,h,Objects.Properties.commit_iff.mpr hit,same,state⟩

theorem skip (regular : Proxy.barrier s.heap i f.key = none)
    (absent : Search s.heap i f.key s.heap.nodes.length none) :
    Runs sys (fetch m i d f) s (.ok d) s := by
  rw [fetch,Runs.read_iff,regular,absent.run]
  exact .done

theorem field {result : Exit Fields} {hit : Found}
    (regular : Proxy.barrier s.heap i f.key = none)
    (present : Search s.heap i f.key s.heap.nodes.length (some hit)) :
    Runs sys (fetch m i d f) s result t ↔
      Runs sys (Act.bind (Act.readOwn i hit.descriptor) (fill m d f)) s result t := by
  rw [fetch,Runs.read_iff,regular,present.run]

theorem read {x : Val} {next : Fields} {hit : Found}
    (regular : Proxy.barrier s.heap i f.key = none)
    (present : Search s.heap i f.key s.heap.nodes.length (some hit))
    (got : Runs sys (Act.readOwn i hit.descriptor) s (.ok x) t)
    (kept : f.fill (callable m t.heap) d x = some next) :
    Runs sys (fetch m i d f) s (.ok next) t := by
  apply (field regular present).mpr
  apply got.thenDo
  rw [fill,Runs.read_iff,kept]
  exact .done

theorem propagate {err : Abrupt} {hit : Found}
    (regular : Proxy.barrier s.heap i f.key = none)
    (present : Search s.heap i f.key s.heap.nodes.length (some hit))
    (got : Runs sys (Act.readOwn i hit.descriptor) s (.error err) t) :
    Runs sys (fetch m i d f) s (.error err) t := by
  apply (field regular present).mpr
  rw [Act.bind]
  exact got.bind .done

inductive Converts (m : Module) (sys : Machine) (src : Nat) :
    World → Fields → List Field → Exit Fields → World → Prop where
  | done {s : World} {d : Fields} : d.valid = true → Converts m sys src s d [] (.ok d) s
  | mixed {s : World} {d : Fields} : d.valid = false → Converts m sys src s d [] (.error .typeError) s
  | next {s u t : World} {d : Fields} {f : Field} : Runs sys (fetch m src d f) s (.ok e) u → Converts m sys src u e fs result t →
      Converts m sys src s d (f::fs) result t
  | abort {s t : World} {d : Fields} {f : Field} : Runs sys (fetch m src d f) s (.error err) t →
      Converts m sys src s d (f::fs) (.error err) t

theorem convert_iff {fs : List Field} {result : Exit Fields} :
    Runs sys (convert m i d fs) s result t ↔ Converts m sys i s d fs result t := by
  constructor
  · induction fs generalizing d s with
    | nil =>
      rw [convert]
      cases ok : d.valid <;> simp only [Bool.false_eq_true,↓reduceIte]
      · intro ran; cases ran; exact .mixed ok
      · intro ran; cases ran; exact .done ok
    | cons f fs ih =>
      rw [convert,Act.bind]
      intro ran
      obtain ⟨err|v,w,first,rest⟩ := Runs.bind_iff.mp ran
      · cases rest; exact .abort first
      · exact .next first (ih rest)
  · intro steps
    induction steps with
    | done ok => rw [convert,ok]; exact .done
    | mixed bad => rw [convert,bad]; exact .done
    | next got _ ih => rw [convert]; exact got.thenDo ih
    | abort got => rw [convert,Act.bind]; exact got.bind .done

end JsProof.Flow.Defs
