import FlowClosure

/-!
Sharing extends the store. Resolution still selects the nearest declaration
and reads its current value. A second closure captures the same locations,
including when an intervening write has changed the contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

namespace Env

variable {v : Option Val} {vs : CellStore} {i : Nat}

theorem kept (found : Module.entryAt vs i = some v) (ys : CellStore) :
    Module.entryAt (vs ++ ys) i = some v := by
  induction vs generalizing i with
  | nil => cases found
  | cons x xs ih =>
    cases i with
    | zero => exact found
    | succ j => exact ih found

theorem newest (vs : CellStore) (x : Option Val) :
    Module.entryAt (vs ++ [x]) vs.length = some x := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem replaced (valid : i < vs.length) (x : Option Val) :
    Module.entryAt (vs.set i x) i = some x := by
  induction vs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ valid)
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ valid)

theorem unaffected {j : Nat} (other : j ≠ i) (vs : CellStore) (x : Option Val) :
    Module.entryAt (vs.set i x) j = Module.entryAt vs j := by
  induction vs generalizing i j with
  | nil => rfl
  | cons v vs ih =>
    cases i <;> cases j
    · exact False.elim (other rfl)
    · rfl
    · rfl
    · exact ih (fun h => other (congrArg Nat.succ h))

theorem frame_extension (f : Frame) (vs : CellStore) :
    ∃ more, (shareFrame f vs).2 = vs ++ more := by
  induction f generalizing vs with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons c cs ih =>
    obtain ⟨x,place,canWrite⟩ := c
    cases place with
    | shared => exact ih vs
    | direct v =>
      cases canWrite with
      | false => exact ih vs
      | true =>
        obtain ⟨more,eq⟩ := ih (vs ++ [some v])
        exact ⟨some v :: more,eq.trans (List.append_assoc _ _ _)⟩

theorem extension (fs : List Frame) (vs : CellStore) :
    ∃ more, (share fs vs).2 = vs ++ more := by
  induction fs generalizing vs with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons f fs ih =>
    obtain ⟨a,front⟩ := frame_extension f vs
    obtain ⟨b,tail⟩ := ih (shareFrame f vs).2
    exact ⟨a ++ b,tail.trans ((congrArg (· ++ b) front).trans (List.append_assoc _ _ _))⟩

theorem reshareFrame (f : Frame) (vs now : CellStore) :
    shareFrame (shareFrame f vs).1 now = ((shareFrame f vs).1,now) := by
  induction f generalizing vs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨x,place,canWrite⟩ := c
    have lift (c : Cell) (us : CellStore) :
        (c :: (shareFrame (shareFrame cs us).1 now).1,
          (shareFrame (shareFrame cs us).1 now).2) = (c :: (shareFrame cs us).1,now) := by
      rw [ih]
    cases place with
    | direct v =>
      cases canWrite with
      | true => exact lift ⟨x,.shared vs.length,true⟩ (vs ++ [some v])
      | false => exact lift ⟨x,.direct v,false⟩ vs
    | shared i => exact lift ⟨x,.shared i,canWrite⟩ vs

theorem reshare (fs : List Frame) (vs now : CellStore) :
    share (share fs vs).1 now = ((share fs vs).1,now) := by
  induction fs generalizing vs with
  | nil => rfl
  | cons f fs ih => simp only [share,reshareFrame,ih]

/-- The hypothesis on an existing read excludes out-of-bounds locations
in fabricated states. It is automatic for a binding still in its frame. -/
inductive Same (vs us : CellStore) : Option Cell → Option Cell → Prop where
  | absent : Same vs us none none
  | found {x a b w} (keeps : ∀ v, read vs a = some v → read us b = some v) :
      Same vs us (some ⟨x,a,w⟩) (some ⟨x,b,w⟩)

theorem extend_read {a : Place} (ok : read vs a = some v) (tail : CellStore) :
    read (vs ++ tail) a = some v := by
  cases a with
  | direct => exact ok
  | shared => exact kept ok tail

theorem Same.extend {us ps p q} (same : Same vs us p q)
    (more : ∃ tail, ps = us ++ tail) : Same vs ps p q := by
  obtain ⟨_,rfl⟩ := more
  cases same with
  | absent => exact .absent
  | found h => exact .found fun _ ok => extend_read (h _ ok) _

theorem Same.weaken {us ps p q} (same : Same vs us p q)
    (more : ∃ tail, vs = ps ++ tail) : Same ps us p q := by
  obtain ⟨_,rfl⟩ := more
  cases same with
  | absent => exact .absent
  | found h => exact .found fun _ ok => h _ (extend_read ok _)

theorem frame_lookup (f : Frame) (vs : CellStore) (name : String) :
    Same vs (shareFrame f vs).2 (f.find? (fun c => c.name == name))
      ((shareFrame f vs).1.find? (fun c => c.name == name)) := by
  induction f generalizing vs with
  | nil => exact .absent
  | cons c cs ih =>
    obtain ⟨x,a,w⟩ := c
    have old : ∀ p w, Same vs (shareFrame cs vs).2
        (some ⟨x,p,w⟩) (some ⟨x,p,w⟩) :=
      fun _ _ => (Same.found (vs := vs) (us := vs) fun _ h => h).extend (frame_extension cs vs)
    cases a with
    | direct v =>
      cases w with
      | true =>
        cases hit : (x == name) <;> simp only [shareFrame,List.find?_cons,hit]
        · exact (ih (vs ++ [some v])).weaken ⟨[some v],rfl⟩
        · apply Same.found
          intro y eq
          cases Option.some.inj eq
          obtain ⟨tail,e⟩ := frame_extension cs (vs ++ [some v])
          rw [e]
          exact kept (newest vs (some v)) tail
      | false =>
        cases hit : (x == name) <;> simp only [shareFrame,List.find?_cons,hit]
        · exact ih vs
        · exact old _ _
    | shared =>
      cases hit : (x == name) <;> simp only [shareFrame,List.find?_cons,hit]
      · exact ih vs
      · exact old _ _

theorem lookup (fs : List Frame) (vs : CellStore) (name : String) :
    Same vs (share fs vs).2 (find name fs) (find name (share fs vs).1) := by
  induction fs generalizing vs with
  | nil => exact .absent
  | cons f fs ih =>
    simp only [share,find]
    have same := (frame_lookup f vs name).extend (extension fs (shareFrame f vs).2)
    generalize e : List.find? _ f = a at same ⊢
    generalize e' : List.find? _ (shareFrame f vs).1 = b at same ⊢
    cases same with
    | absent => exact (ih _).weaken (frame_extension f vs)
    | found h => exact .found h


/-- Resolving an assignment to a shared location never replaces any
frame or creates a shadow binding. -/
theorem writeFrame_shared {f : Frame} {name x}
    (found : f.find? (fun c => c.name == name) = some ⟨x,.shared i,true⟩) (v : Val) :
    writeFrame name v f = some (.ok (f,some i)) := by
  induction f with
  | nil => cases found
  | cons c cs ih =>
    cases hit : (c.name == name) with
    | true =>
      simp only [List.find?_cons,hit] at found
      rw [writeFrame,hit]
      cases Option.some.inj found
      rfl
    | false =>
      simp only [List.find?_cons,hit] at found
      rw [writeFrame,hit]
      simp only [Bool.false_eq_true,↓reduceIte,ih found]
      rfl

theorem writeFrame_miss {f : Frame} {name}
    (absent : f.find? (fun c => c.name == name) = none) (v : Val) :
    writeFrame name v f = none := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    cases hit : (c.name == name) with
    | true => simp only [List.find?_cons,hit] at absent; cases absent
    | false =>
      simp only [List.find?_cons,hit] at absent
      rw [writeFrame,hit]
      simp only [Bool.false_eq_true,↓reduceIte,ih absent]
      rfl

theorem write_shared {fs : List Frame} {name x}
    (found : find name fs = some ⟨x,.shared i,true⟩) (v : Val) :
    write name v fs = some (.ok (fs,some i)) := by
  induction fs with
  | nil => cases found
  | cons f fs ih =>
    rw [find] at found
    cases hit : f.find? (fun c => c.name == name) with
    | none =>
      rw [hit] at found
      rw [write,writeFrame_miss hit]
      dsimp only
      rw [ih found]
      rfl
    | some c =>
      rw [hit] at found
      cases Option.some.inj found
      rw [write,writeFrame_shared hit]
      rfl

end Env

variable {m : Module} {s : World} {name x : String} {i : Nat} {v : Val}

theorem Closure.reference {value : Option Val} (found : Module.reference m s x = some value) (ps body hint) :
    Module.reference m (allocate s ps body hint) x = some value := by
  change Module.reference m {s with
    frames := (Env.share s.frames s.heap.extra.cells).1
    heap := {s.heap with extra := {s.heap.extra with
      cells := (Env.share s.frames s.heap.extra.cells).2}}} x = _
  rw [Module.reference] at found ⊢
  dsimp only
  have same := Env.lookup s.frames s.heap.extra.cells x
  generalize Env.find x s.frames = a at found same
  generalize Env.find x (Env.share s.frames s.heap.extra.cells).1 = b at same ⊢
  cases same with
  | absent => exact found
  | found preserve => exact preserve _ found

theorem Closure.lookup (found : Module.lookup m s x = some v) (ps body hint) :
    Module.lookup m (allocate s ps body hint) x = some v :=
  Module.lookup_iff.mpr (reference (Module.lookup_iff.mp found) ps body hint)

theorem Runs.write_shared {sys : Machine} {old : Val}
    (found : Env.find name s.frames = some ⟨x,.shared i,true⟩)
    (valid : i < s.heap.extra.cells.length)
    (ready : Module.entryAt s.heap.extra.cells i = some (some old)) (v : Val) :
    Runs sys (Act.assignLocal name v) s (.ok v)
      {s with heap := Env.replaceCell s.heap i v} := by
  rw [Act.assignLocal,Runs.read_iff,Env.assignment,found]
  dsimp only [Env.read]
  rw [ready,Env.write_shared found]
  dsimp only
  rw [ite_eq_left valid]
  exact .write .done

/-- The observer may be a different closure or its original caller.
Its frames and receiver may differ from the writer's. -/
theorem Closure.read_write {observer : World} {w}
    (same : Env.find name observer.frames = some ⟨x,.shared i,w⟩)
    (valid : i < s.heap.extra.cells.length) (v : Val) :
    Module.lookup m {observer with heap := Env.replaceCell s.heap i v} name = some v := by
  rw [Module.lookup_iff,Module.reference]
  dsimp only
  rw [same]
  exact Env.replaced valid (some v)

end JsProof.Flow
