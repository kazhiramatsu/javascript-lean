import ObjectKeys

/-! Object.getOwnPropertyDescriptors on ordinary objects, parametrized
by FromPropertyDescriptor. Neither reading [[GetOwnProperty]] nor
creating an own data property on the fresh output invokes user code.
Consequently the output node can be committed in one step, after
allocating each descriptor object in [[OwnPropertyKeys]] order. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.OwnDescriptors

variable {S : Type}

def visit (bag : Descriptor → Object) (src : Object) :
    List Key → Heap S → Object → Object × Heap S
  | [],h,r => (r,h)
  | k :: ks,h,r =>
    match src.own k with
    | none => visit bag src ks h r
    | some d =>
      let (j,u) := h.allocate (bag d)
      visit bag src ks u (r.put k (.fresh (.object j)))

inductive Steps (bag : Descriptor → Object) (src : Object) :
    List Key → Heap S → Object → Object → Heap S → Prop where
  | done : Steps bag src [] h r r h
  | skip : src.own k = none → Steps bag src ks h r b t →
      Steps bag src (k::ks) h r b t
  | next : src.own k = some d → h.allocate (bag d) = (j,u) →
      Steps bag src ks u (r.put k (.fresh (.object j))) b t →
      Steps bag src (k::ks) h r b t

def blank (proto : ObjectId) : Object := { prototype := some proto }

def run (proto : ObjectId) (bag : Descriptor → Object) (h : Heap S) (src : Object) :=
  let (i,u) := h.allocate (blank proto)
  let (result,t) := visit bag src src.ownKeys u (blank proto)
  (i,t.setNode i result)

def Built (proto : ObjectId) (bag : Descriptor → Object) (h : Heap S)
    (src : Object) (i : ObjectId) (t : Heap S) : Prop :=
  ∃ u b s, h.allocate (blank proto) = (i,u) ∧
    Steps bag src src.ownKeys u (blank proto) b s ∧ s.setNode i b = t

variable {bag : Descriptor → Object} {src r b : Object} {ks : List Key}
  {h t : Heap S} {proto i : ObjectId}

theorem Steps.complete (ok : Steps bag src ks h r b t) :
    visit bag src ks h r = (b,t) := by
  induction ok with
  | done => rfl
  | skip missing _ rest => rw [visit,missing]; exact rest
  | next own alloc _ rest => rw [visit,own]; simp only [alloc]; exact rest

theorem visit_steps (bag : Descriptor → Object) (src : Object) (ks : List Key)
    (h : Heap S) (r : Object) :
    Steps bag src ks h r (visit bag src ks h r).1 (visit bag src ks h r).2 := by
  induction ks generalizing h r with
  | nil => exact .done
  | cons k ks ih =>
    rw [visit]
    cases read : src.own k with
    | none => exact .skip read (ih h r)
    | some d => exact .next read rfl (ih _ _)

theorem run_iff : run proto bag h src = (i,t) ↔ Built proto bag h src i t := by
  constructor
  · intro ok
    unfold run at ok
    cases ok
    exact ⟨_,_,_,rfl,visit_steps _ _ _ _ _,rfl⟩
  · rintro ⟨u,b,s,alloc,steps,rfl⟩
    unfold run
    simp only [alloc,steps.complete]

end JsProof.Objects.OwnDescriptors
