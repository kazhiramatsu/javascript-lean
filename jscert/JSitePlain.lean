import JSiteVisible

/-!
The ES5 restriction excludes symbol *values*, including data descriptors
and values nested in state, continuations, lists and partial descriptors.
Object keys and object identifiers do not enter this test. Only the
descriptor returned by own is observable for each key. This test is
independent of allocation and of the separate T.ok check.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
set_option backward.match.sparseCases false
set_option Elab.async false

def Data : Objects.Value → Prop
  | .symbol _ => False
  | _ => True

def Property : Descriptor → Prop
  | .data v .. => Data v
  | .accessor .. => True

def Record (o : Objects.Object) : Prop :=
  ∀ k d, o.own k = some d → Property d

def Fields (f : Objects.Properties.Fields) : Prop := ∀ v, f.value = some v → Data v

mutual
  def Free : T → Prop
    | .val v => Data v
    | .z _ | .fault _ => True
    | .attr d => Property d
    | .fields f => Fields f
    | .obj o => Record o
    | .node _ xs => FreeList xs
  termination_by structural t => t

  def FreeList : List T → Prop
    | [] => True
    | x::xs => Free x ∧ FreeList xs
  termination_by structural xs => xs
end

variable {x y d : T} {xs ys : List T}

theorem node {k : String} (h : FreeList xs) : Free (.node k xs) := by rw [Free]; exact h

theorem Free.parts (h : Free x) : FreeList x.args := by
  cases x <;> simp only [Free, T.args, FreeList] at * <;> first | trivial | assumption

theorem FreeList.item (h : FreeList xs) (mem : x ∈ xs) : Free x := by
  induction xs with
  | nil => cases mem
  | cons a l ih =>
    rw [FreeList] at h
    rcases List.mem_cons.mp mem with rfl | p
    · exact h.1
    · exact ih h.2 p

theorem FreeList.each (h : ∀ t ∈ xs, Free t) : FreeList xs := by
  induction xs with
  | nil => rw [FreeList]; trivial
  | cons a l ih =>
    rw [FreeList]
    exact ⟨h _ (.head _),ih (fun t m => h t (.tail _ m))⟩

theorem FreeList.get (h : FreeList xs) (i : Nat) (fallback : Free d) :
    Free (xs[i]?.getD d) := by
  cases e : xs[i]? with
  | none => exact fallback
  | some t => exact h.item (List.mem_of_getElem? e)

theorem FreeList.join (h : FreeList xs) (g : FreeList ys) : FreeList (xs ++ ys) := by
  apply each
  intro t m
  exact (List.mem_append.mp m).elim h.item g.item

theorem FreeList.update (h : FreeList xs) (i : Nat) (v : Free y) :
    FreeList (xs.set i y) := by
  induction xs generalizing i with
  | nil => exact h
  | cons a ts ih =>
    rw [FreeList] at h
    cases i with
    | zero => exact ⟨v,h.2⟩
    | succ i => exact ⟨h.1,ih h.2 i⟩

theorem Free.part (h : Free x) (i : Nat) : Free (x.atN i) :=
  h.parts.get _ (by rw [Free]; trivial)

theorem Free.change (h : Free x) (i : Nat) (v : Free y) :
    Free (x.replaceAt i y) := node (h.parts.update i v)

theorem Free.both (h : Free x) (g : Free y) : Free (pair x y) := node ⟨h,g,trivial⟩
theorem Free.wrap (h : Free x) : Free (present x) := node ⟨h,trivial⟩

theorem Free.read (h : Free x) (k : T) (fallback : Free d) :
    Free (getKey x k d) := by
  unfold getKey
  cases e : x.args.find? (fun p => p.atN 0 == k) with
  | none => exact fallback
  | some t => exact (h.parts.item (List.mem_of_find?_eq_some e)).part 1

theorem Free.remove (h : Free x) (k : T) : Free (removeKey x k) :=
  node (FreeList.each fun _ mem => h.parts.item (List.mem_filter.mp mem).1)

theorem Free.put (h : Free x) (key : Free d) (g : Free y) : Free (putKey x d y) :=
  node ⟨key.both g,(h.remove d).parts⟩

theorem Free.asValue (h : Free x) : Free (asVal x) := by
  cases x <;> first | exact h | trivial

theorem original (h : Free (asVal x)) : Free x := by
  cases x <;> first | exact h | trivial

theorem Free.result {k : String} (h : Free x) (lab : Free y) :
    Free (result k x y) := node ⟨trivial,h.asValue,lab,trivial⟩

theorem Free.out (s : Free x) (r : Free y) : Free (.node "out_ter" [x,y]) :=
  node ⟨s,r,trivial⟩

theorem Free.symbol {v : E .t_value} (h : Free v.val) : Total.Site.Visible.Ordinary v := by
  intro i eq
  rw [eq,Free] at h
  exact h

theorem Free.connected {s} (h : Total.Heap.Linked s x) : Free x := by
  induction x using T.rec (motive_2 := fun ys => Total.Heap.LinkedAll s ys → FreeList ys) with
  | val v =>
    simp only [Total.Heap.Linked,Free] at *
    cases v <;> first | trivial | exact h
  | z => trivial
  | attr d =>
    simp only [Total.Heap.Linked,Free] at *
    cases d with
    | accessor => trivial
    | data v => cases v <;> first | trivial | exact h
  | obj o =>
    rw [Total.Heap.Linked] at h
    rw [Free]
    intro k d found
    have live := h.own k d found
    cases d with
    | accessor => trivial
    | data v => cases v <;> first | trivial | exact live
  | fields | fault => rw [Total.Heap.Linked] at h; cases h
  | node _ _ ih => rw [Total.Heap.Linked] at h; exact node (ih h)
  | nil => trivial
  | cons _ _ ih it =>
    rename_i hs
    rw [Total.Heap.LinkedAll] at hs
    exact ⟨ih hs.1,it hs.2⟩

theorem initial_free : Free initial := Free.connected Total.Heap.initial_linked

end JsProof.JSCert.Typed.NoSymbols
