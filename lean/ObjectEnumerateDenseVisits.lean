import ObjectEnumerateFirst
import ObjectForInSilent

/-!
For-in over a dense array of strings with a silent prototype chain.
The result records every indexed data read in traversal order. Presence
is preserved in both directions even if several cells hold one name.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
open Values
open JsProof.Objects.ForIn (Silent Walk still start)
variable {S : Type} {t : Heap S} {i : ObjectId} {o : Object} {d : Descriptor}
  {k : Key} {xs : List Value} {n : Nat}

def row (n : Nat) (xs : List Value) : Object :=
  {properties := Arrays.cells n (xs.map some)}

theorem in_row (seen : (row n xs).own k = some d) :
    ∃ v ∈ xs, d = .fresh v := by
  induction xs generalizing n with
  | nil => cases seen
  | cons v vs ih =>
    change (if k = Assign.indexKey n then some (.fresh v)
      else (row (n+1) vs).own k) = some d at seen
    by_cases eq : k = Assign.indexKey n
    · rw [ite_eq_left eq] at seen
      cases seen
      exact ⟨v,.head _,rfl⟩
    · rw [ite_eq_right eq] at seen
      obtain ⟨x,mem,same⟩ := ih seen
      exact ⟨x,.tail _ mem,same⟩

theorem enumerable_cell {proto}
    (built : Arrays.literal proto (xs.map some) = some o)
    (hit : o.own k = some d) (visible : d.enumerable = true) :
    ∃ v ∈ xs, d = .fresh v := by
  unfold Arrays.literal at built
  split at built
  · cases built
    change (if k = Assign.lengthKey then some (Arrays.lengthDesc (xs.map some).length true)
      else (row 0 xs).own k) = some d at hit
    by_cases length : k = Assign.lengthKey
    · rw [ite_eq_left length] at hit
      cases hit
      cases visible
    · rw [ite_eq_right length] at hit
      exact in_row hit
  · cases built

def Visits (o : Object) : List Text → List Text → Prop
  | [],[] => True
  | k::ks,s::ss => o.own (.string k) = some (.fresh (spelling s)) ∧ Visits o ks ss
  | _,_ => False

theorem Visits.read {ks ss} (path : Visits o ks ss) (node : t.node i = some o)
    (call : Calls S) : ∀ s ∈ ss, ∃ k ∈ ks,
      Get call t i (.string k) (.object i) 1 (.normal (spelling s),t) := by
  induction ks generalizing ss with
  | nil =>
    cases ss with
    | nil => intro _ miss; cases miss
    | cons => cases path
  | cons q qs ih =>
    cases ss with
    | nil => cases path
    | cons x rest =>
      obtain ⟨own,tail⟩ := path
      intro s member
      cases member with
      | head => exact ⟨q,.head _,some ⟨i,_⟩,.own node own,.data⟩
      | tail _ inside =>
        obtain ⟨k,mem,read⟩ := ih tail s inside
        exact ⟨k,.tail _ mem,read⟩

theorem Visits.contains {ks ss k s} (path : Visits o ks ss) (mem : k ∈ ks)
    (own : o.own (.string k) = some (.fresh (spelling s))) : s ∈ ss := by
  induction ks generalizing ss with
  | nil => cases mem
  | cons q qs ih =>
    cases ss with
    | nil => cases path
    | cons x tail =>
      obtain ⟨head,next⟩ := path
      cases mem with
      | head =>
        rw [head] at own
        cases own
        exact .head _
      | tail _ nextKey => exact .tail _ (ih next nextKey)

theorem visit_list {ks : List Text}
    (ready : ∀ k ∈ ks, ∃ s, spelling s ∈ xs ∧ o.own (.string k) = some (.fresh (spelling s))) :
    ∃ ss, Visits o ks ss ∧ ∀ s ∈ ss, spelling s ∈ xs := by
  induction ks with
  | nil => exact ⟨[],True.intro,by intro _ miss; cases miss⟩
  | cons k ks ih =>
    obtain ⟨s,inside,own⟩ := ready k (.head _)
    obtain ⟨ss,tail,all⟩ := ih (fun q m => ready q (.tail _ m))
    refine ⟨s::ss,⟨own,tail⟩,?_⟩
    intro q mem
    cases mem with
    | head => exact inside
    | tail _ rest => exact all q rest

def Iterated (t : Heap S) (i : ObjectId) (xs : List Value) (ss : List Text) : Prop :=
  ∃ array ks, t.node i = some array ∧ Walk still t (start i) ks t ∧
    Visits array ks ss ∧ ∀ s, s ∈ ss ↔ spelling s ∈ xs

theorem iterate_dense {proto} (node : t.node i = some o)
    (built : Arrays.literal proto (xs.map some) = some o) (quiet : Silent t o.prototype)
    (texts : ∀ v ∈ xs, ∃ s, v = spelling s) :
    ∃ ss, Iterated t i xs ss := by
  obtain ⟨cost,terminates⟩ := quiet.terminates
  obtain ⟨ks,ran⟩ := ForIn.from_node node terminates [] _ (Nat.le_refl _)
  have walk := ForIn.sound ran
  have exactKeys := (walk.exact i).2.2
  have ready : ∀ k ∈ ks, ∃ s, spelling s ∈ xs ∧ o.own (.string k) = some (.fresh (spelling s)) := by
    intro k mem
    have visible := (exactKeys k).mp mem
    cases own : o.own (.string k) with
    | none => exact False.elim (quiet.hidden k ((ForIn.parent_visible node own).mp visible))
    | some d =>
      obtain ⟨v,contains,rfl⟩ := enumerable_cell built own ((ForIn.own_visible node own).mp visible)
      obtain ⟨s,rfl⟩ := texts v contains
      exact ⟨s,contains,rfl⟩
  obtain ⟨ss,path,valid⟩ := visit_list ready
  refine ⟨ss,o,ks,node,walk,path,fun s => ⟨valid s,?_⟩⟩
  intro occurs
  obtain ⟨j,lt,hit,_⟩ := first_spelling occurs
  have bound : xs.length ≤ Arrays.maxLength := by
    unfold Arrays.literal at built
    rw [List.length_map] at built
    split at built
    · assumption
    · cases built
  have own := Arrays.literal_slot built j (Nat.lt_of_lt_of_le lt bound)
  rw [dense_at,hit] at own
  let name := (Nat.toDigits 10 j).map Char.toNat
  have cell : o.own (.string name) = some (.fresh (spelling s)) := own
  exact path.contains ((exactKeys name).mpr ((ForIn.own_visible node cell).mpr rfl)) cell

end JsProof.Objects.Enumerate
