import ObjectCollectDescriptors

/-! The second pass of ObjectDefineProperties. Completed entries are
applied left to right. A rejected write preserves the writes that
precede it. A failure during collection never starts the write pass. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

variable {S : Type}

def commit (h : Heap S) (i : ObjectId) : Entries → Option (Outcome S Value)
  | [] => some (.normal (.object i),h)
  | (k,d) :: ds =>
    match h.node i with
    | none => none
    | some o =>
      match define o k d with
      | none => some (.typeError,h)
      | some updated => commit (h.setNode i updated) i ds

inductive Writes (i : ObjectId) : Heap S → Entries → Outcome S Value → Prop where
  | finish : Writes i h [] (.normal (.object i),h)
  | stop : h.node i = some o → (¬ ∃ t, Applied o k d t) →
      Writes i h ((k,d) :: ds) (.typeError,h)
  | step : h.node i = some o → Applied o k d updated →
      Writes i (h.setNode i updated) ds out → Writes i h ((k,d) :: ds) out

def defineProperties (hooks : Hooks S) (h : Heap S) (fuel : Nat) (i src : ObjectId) :
    Option (Outcome S Value) := do
  let obj ← h.node src
  let entries ← collect hooks fuel h src obj.ownKeys
  entries.bind fun ds t => commit t i ds

inductive DefinesMany (hooks : Hooks S) (h : Heap S) (fuel : Nat) (i src : ObjectId) :
    Outcome S Value → Prop where
  | error : h.node src = some o → Collects hooks fuel src h o.ownKeys (.typeError,t) →
      DefinesMany hooks h fuel i src (.typeError,t)
  | abrupt : h.node src = some o → Collects hooks fuel src h o.ownKeys (.throwValue x,t) →
      DefinesMany hooks h fuel i src (.throwValue x,t)
  | ready : h.node src = some o → Collects hooks fuel src h o.ownKeys (.normal entries,t) →
      Writes i t entries out → DefinesMany hooks h fuel i src out

variable {h t : Heap S} {i src : ObjectId} {ds : Entries} {out : Outcome S Value}
  {hooks : Hooks S} {fuel : Nat}

theorem Writes.run (a : Writes i h ds out) : commit h i ds = some out := by
  induction a with
  | finish => rfl
  | stop node denied => simp only [commit,node,rejected_iff.mpr denied]
  | step node changed _ ih => simp only [commit,node,define_iff.mpr changed,ih]

theorem commit_iff : commit h i ds = some out ↔ Writes i h ds out := by
  refine ⟨?_,Writes.run⟩
  induction ds generalizing h with
  | nil => intro e; cases e; exact .finish
  | cons entry rest ih =>
    obtain ⟨k,d⟩ := entry
    rw [commit]
    cases node : h.node i with
    | none => intro e; cases e
    | some o =>
      simp only
      cases action : define o k d with
      | none => intro e; cases e; exact .stop node (rejected_iff.mp action)
      | some updated => intro e; exact .step node (define_iff.mp action) (ih e)

theorem Writes.frame (a : Writes i h ds out) :
    out.2.extra = h.extra ∧ ∀ j, j ≠ i → out.2.node j = h.node j := by
  induction a with
  | finish | stop => exact ⟨rfl,fun _ _ => rfl⟩
  | step _ _ _ ih =>
    exact ⟨ih.1,fun j ne => (ih.2 j ne).trans (Heap.node_setNode_other _ ne _)⟩

theorem Writes.failure (a : Writes i h ds out) (bad : out.1 = .typeError) :
    ∃ before k d after o, ds = before ++ (k,d) :: after ∧
      Writes i h before (.normal (.object i),out.2) ∧ out.2.node i = some o ∧
      ¬ ∃ updated, Applied o k d updated := by
  induction a with
  | finish => cases bad
  | stop node denied => exact ⟨[],_,_,_,_,rfl,.finish,node,denied⟩
  | step node action _ ih =>
    obtain ⟨before,k,d,after,o,rfl,writes,found,reject⟩ := ih bad
    exact ⟨_ :: before,k,d,after,o,rfl,.step node action writes,found,reject⟩

theorem DefinesMany.run (a : DefinesMany hooks h fuel i src out) :
    defineProperties hooks h fuel i src = some out := by
  unfold defineProperties
  cases a with
  | error present scan | abrupt present scan =>
    simp only [present,bind,Option.bind,scan.run]
    rfl
  | ready present scan writes =>
    simp only [present,bind,Option.bind,scan.run]
    exact writes.run

theorem defineProperties_iff :
    defineProperties hooks h fuel i src = some out ↔ DefinesMany hooks h fuel i src out := by
  refine ⟨?_,DefinesMany.run⟩
  unfold defineProperties
  cases present : h.node src with
  | none => intro e; cases e
  | some obj =>
    simp only [bind,Option.bind]
    cases gathered : collect hooks fuel h src obj.ownKeys with
    | none => intro e; cases e
    | some result =>
      obtain ⟨result,t⟩ := result
      cases result with
      | normal entries => intro e; exact .ready present (collect_iff.mp gathered) (commit_iff.mp e)
      | typeError => intro e; cases e; exact .error present (collect_iff.mp gathered)
      | throwValue => intro e; cases e; exact .abrupt present (collect_iff.mp gathered)

theorem DefinesMany.deterministic {other} (a : DefinesMany hooks h fuel i src out)
    (b : DefinesMany hooks h fuel i src other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

theorem DefinesMany.success {v : Value} (a : DefinesMany hooks h fuel i src (.normal v,t)) :
    ∃ o mid entries, h.node src = some o ∧
      Collects hooks fuel src h o.ownKeys (.normal entries,mid) ∧
      (entries.map Prod.fst).Sublist o.ownKeys ∧
      (∀ pair ∈ entries, pair.2.valid = true) ∧ Writes i mid entries (.normal v,t) := by
  cases a with
  | ready node scan writes =>
    obtain ⟨order,good⟩ := scan.order rfl
    exact ⟨_,_,_,node,scan,order,good,writes⟩

end JsProof.Objects.Properties
