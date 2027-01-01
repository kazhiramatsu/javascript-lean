import JSiteReachPost

/-!
Keep the state of a saved reply even if it is normal. A continuation can
also carry a nested expression. Selection of an abrupt outcome alone
would skip both cases. Indices are zero-based, as in outPositions.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def embedded : String → List Nat
  | "spec_convert_twice" => [0,1]
  | "spec_convert_twice_1" => [1]
  | "spec_entering_eval_code" => [2]
  | "spec_entering_eval_code_1" | "spec_entering_eval_code_2" => [1]
  | "spec_entering_func_code" => [3]
  | "spec_entering_func_code_1" | "spec_entering_func_code_3" => [5]
  | "spec_entering_func_code_2" => [4]
  | "spec_entering_func_code_4" => [1]
  | "spec_object_default_value_sub_1" | "spec_object_default_value_sub_2" => [2]
  | "spec_object_default_value_sub_3" => [1]
  | _ => []

abbrev Position := Option (String × Nat × Bool)

abbrev deletion := "spec_env_record_delete_binding_1"

abbrev Index (k : String) (p : Position) (ns : List Nat) :=
  OutSelection.plan k = p ∧ embedded k = ns ∧ k ≠ deletion

def Payload (base : Watch) : Bool → T → Prop
  | true => Reply base
  | false => Outcome base

/-- Out-of-range indices are never dispatched by a successful rule.
    This guard admits a nullary atom regardless of its spelling. -/
def Slot (base : Watch) (b : Bool) (x : T) :=
  x ≠ .fault "index" → Payload base b x

theorem availableSlot {base : Watch} {x : T} {b : Bool} (h : Slot base b x) (ok : x.ok = true) :
    Payload base b x := h (by rintro rfl; simp [T.ok] at ok)

def Direct (base : Watch) (x : T) : Prop :=
  ∀ k i b, OutSelection.plan x.tag = some (k,i,b) → Slot base b (x.atN i)

inductive Within : T → T → Prop where
  | self {x} : Within x x
  | descend {x y : T} {i} : i ∈ embedded x.tag → Within (x.atN i) y → Within x y

/-- An initial deletion can only carry the object form. The source-code
typing judgment has no declaration-record producer at a structural node.
An atom with the same spelling cannot match the nonempty constructor. -/
def Gate (base : Watch) (x : T) : Prop :=
  x.tag = deletion → x.atN 0 ≠ .fault "index" →
    Bound (base.root.atN 1) (x.atN 0) ∧ (x.atN 2).tag ≠ "env_record_decl"

def Control (base : Watch) (x : T) := ∀ y, Within x y → Direct base y ∧ Gate base y

/-- A deletion introduced by this step may target an environment
allocated since the root. Only the active operation can do so. -/
def Admitted (base : Watch) (s x : T) :=
  Control base x ∨ (x.tag = deletion ∧ Bound (s.atN 1) (x.atN 0) ∧
    getKey (s.atN 1) (x.atN 0) = x.atN 2)

variable {base : Watch} {s x y : T} {k : String} {p : Position} {ns : List Nat} {xs : List T}

theorem control_iff :
    Control base x ↔ (Direct base x ∧ Gate base x) ∧ ∀ i ∈ embedded x.tag, Control base (x.atN i) := by
  constructor
  · exact fun h => ⟨h _ .self, fun _ mem _ sub => h _ (.descend mem sub)⟩
  · intro h y sub
    cases sub with
    | self => exact h.1
    | descend mem tail => exact h.2 _ mem y tail

theorem clear (idx : Index x.tag none []) : Control base x := by
  apply control_iff.mpr
  refine ⟨⟨?_,fun e => (idx.2.2 e).elim⟩,?_⟩
  · intro k i b hit
    rw [idx.1] at hit
    contradiction
  · rw [idx.2.1]
    exact fun _ h => nomatch h

theorem Admitted.direct (c : Admitted base s x) (y : T) (path : Within x y) : Direct base y := by
  rcases c with c | ⟨tag,_⟩
  · exact (c y path).1
  · cases path with
    | self =>
      intro k i b hit
      rw [tag] at hit
      change none = some (k,i,b) at hit
      cases hit
    | descend h _ =>
      rw [tag] at h
      change _ ∈ ([] : List Nat) at h
      cases h

theorem Admitted.bound (c : Admitted base s x) (keep : Retains base s)
    (tag : x.tag = deletion) (present : x.atN 0 ≠ .fault "index") :
    Bound (s.atN 1) (x.atN 0) ∧
      ((x.atN 2).tag = "env_record_decl" → (getKey (s.atN 1) (x.atN 0)).tag = "env_record_decl") := by
  rcases c with c | ⟨_,live,lookup⟩
  · have allowed := (c _ .self).2 tag present
    exact ⟨keep.environments _ allowed.1,fun bad => (allowed.2 bad).elim⟩
  · exact ⟨live,fun yes => (congrArg T.tag lookup).trans yes⟩

theorem presentInj {x y : T} (eq : present x = present y) : x = y :=
  congrArg (fun z : T => z.atN 0) eq

theorem absentNe {x : T} (eq : absent = present x) : False :=
  absurd (congrArg T.tag eq) (by decide : "None" ≠ "Some")

theorem fromAbort (c : Admitted base s x) (ok : y.ok = true) (eq : outAt x = present y) : Outcome base y := by
  unfold outAt at eq
  split at eq
  · exact (absentNe eq).elim
  next k i b hit =>
    have d := c.direct _ .self k i b hit
    cases b
    · have same := presentInj (show present (x.atN i) = present y from eq)
      rw [same] at d
      exact availableSlot d ok
    · change (if (x.atN i).tag == "specret_out" then present ((x.atN i).atN 0)
          else absent) = present y at eq
      split at eq
      next isOut =>
        have tag := beq_iff_eq.mp isOut
        have passed : Reply base (x.atN i) := d (by
          intro bad
          rw [bad] at tag
          exact absurd tag (by decide : "" ≠ "specret_out"))
        exact presentInj eq ▸ passed.thrown tag
      · exact (absentNe eq).elim

def Selected (base : Watch) (xs : List T) : Position → Prop
  | none => True
  | some (_,i,b) => Slot base b (xs[i]?.getD (.fault "index"))

def Nested (base : Watch) (xs : List T) : List Nat → Prop
  | [] => True
  | i::is => Control base (xs[i]?.getD (.fault "index")) ∧ Nested base xs is

theorem unpackNested :
    Nested base xs ns ↔ ∀ i ∈ ns, Control base (xs[i]?.getD (.fault "index")) := by
  induction ns with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | cons i is ih => rw [Nested,ih,List.forall_mem_cons]

theorem selectSlot (hit : OutSelection.plan k = p) :
    Direct base (.node k xs) ↔ Selected base xs p := by
  unfold Direct
  change (∀ k' i b, OutSelection.plan k = some (k',i,b) → _) ↔ _
  rw [hit]
  cases p with
  | none => exact ⟨fun _ => trivial, fun _ _ _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨k',i,b⟩ := p
    exact ⟨fun h => h k' i b rfl, fun h _ _ _ e => by cases e; exact h⟩

theorem selectedNode (idx : Index k p ns) :
    Control base (.node k xs) ↔ Selected base xs p ∧ Nested base xs ns := by
  rw [control_iff,selectSlot idx.1,unpackNested,← idx.2.1]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun tag => (idx.2.2 tag).elim⟩,h.2⟩⟩

theorem node (rt : route k xs.length = some (k,xs.length,"node")) (idx : Index k p ns)
    (ok : (op {} k xs).ok = true) :
    Control base (op {} k xs) ↔ Selected base xs p ∧ Nested base xs ns := by
  rw [Invariant.node_eq rt (Site.inputs _ _ ok)]
  exact selectedNode idx

theorem readNode (rt : route k xs.length = some (k,xs.length,"node")) (idx : Index k p ns)
    (ok : (op {} k xs).ok = true) (c : Admitted base s (op {} k xs)) :
    Selected base xs p ∧ Nested base xs ns := by
  rcases c with c | ⟨tag,_⟩
  · exact (node rt idx ok).mp c
  · rw [Invariant.node_eq rt (Site.inputs _ _ ok)] at tag
    exact (idx.2.2 tag).elim

end JsProof.JSCert.Typed.Reach
