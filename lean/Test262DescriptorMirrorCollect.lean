import Test262DescriptorMirrorFields

/-! Ordinary own-key snapshots. A fresh result is reserved before the
walk. It cannot be observed until the walk finishes, so its new fields
can be accumulated in creation order and installed in a single write.
The source object is stable throughout and no accessor is invoked. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (attributes normalObject)

abbrev Rows := List (Key × Descriptor)
variable {S : Type}

def gather (source : Object) (h : Heap S) : List Key → Option (Rows × Heap S)
  | [] => some ([],h)
  | k :: ks => do
    let d ← source.own k
    let (j,t) := h.allocate (attributes d)
    let (rest,u) ← gather source t ks
    return ((k,.fresh (.object j)) :: rest,u)

inductive Captured (source : Object) : Heap S → List Key → Rows → Heap S → Prop where
  | done : Captured source h [] [] h
  | take : source.own k = some d → Captured source (h.allocate (attributes d)).2 ks rest t →
      Captured source h (k :: ks) ((k,.fresh (.object h.nodes.length)) :: rest) t

variable {source : Object} {h t : Heap S} {ks : List Key} {rows : Rows}

theorem capture_iff : gather source h ks = some (rows,t) ↔ Captured source h ks rows t := by
  constructor
  · intro ok
    induction ks generalizing h rows with
    | nil => cases ok; exact .done
    | cons k ks ih =>
      rw [gather] at ok
      obtain ⟨_,own,next⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,capture,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      exact .take own (ih capture)
  · intro ok
    induction ok with
    | done => rfl
    | take own _ ih =>
      rw [gather]
      exact Assign.bind_some_iff.mpr ⟨_,own,Assign.bind_some_iff.mpr ⟨_,ih,rfl⟩⟩

theorem total (h : Heap S) (valid : ∀ k ∈ ks, k ∈ source.ownKeys) :
    ∃ rows t, Captured source h ks rows t := by
  induction ks generalizing h with
  | nil => exact ⟨_,_,.done⟩
  | cons k ks ih =>
    have defined := (source.mem_ownKeys k).mp (valid k (.head _))
    cases eq : source.own k with
    | none => rw [eq] at defined; cases defined
    | some d =>
      obtain ⟨_,_,rest⟩ := ih (h.allocate (attributes d)).2
        (fun j member => valid j (.tail _ member))
      exact ⟨_,_,.take eq rest⟩

theorem Captured.order (done : Captured source h ks rows t) :
    rows.map Prod.fst = ks := by
  induction done with
  | done => rfl
  | take _ _ ih => rw [List.map_cons,ih]

theorem Captured.frame (done : Captured source h ks rows t) :
    t.extra = h.extra ∧ ∀ j o, h.node j = some o → t.node j = some o := by
  induction done with
  | done => exact ⟨rfl,fun _ _ p => p⟩
  | take _ _ ih => exact ⟨ih.1,fun j o prior => ih.2 j o (Heap.allocate_preserves prior _)⟩

def image (rows : Rows) : Object := {normalObject with properties := rows}

theorem Captured.lookup (done : Captured source h ks rows t) {k : Key} {d}
    (member : k ∈ ks) (own : source.own k = some d) :
    ∃ j, (image rows).own k = some (.fresh (.object j)) ∧
      t.node j = some (attributes d) ∧ h.node j = none := by
  induction done with
  | done => cases member
  | @take key desc tail items finish start observed rest ih =>
    change (∃ j, (if k = key then some (.fresh (.object start.nodes.length))
      else (image items).own k) = some (.fresh (.object j)) ∧ _)
    by_cases eq : k = key
    · subst key
      rw [own] at observed
      cases observed
      exact ⟨_,ite_eq_left rfl,rest.frame.2 _ _ (Heap.node_allocate start (attributes d)),
        Heap.allocate_fresh start (attributes d)⟩
    · have tailMember : k ∈ tail := by
        cases member with
        | head => exact False.elim (eq rfl)
        | tail _ found => exact found
      obtain ⟨j,field,final,fresh⟩ := ih tailMember
      refine ⟨j,(ite_eq_right eq).trans field,final,?_⟩
      cases hit : start.node j with
      | none => rfl
      | some o =>
        have bad := fresh.symm.trans (Heap.allocate_preserves hit (attributes desc))
        cases bad

end JsProof.Test262.DescriptorMirror
