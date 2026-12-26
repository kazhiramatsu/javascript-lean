import ObjectRules

/- Every ordinary lookup in a finite, linked acyclic graph succeeds
   within the number of allocated nodes. Individual searches may
   succeed even when another part of the heap contains a cycle. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects

variable {S : Type}

def Heap.Valid (h : Heap S) : Option ObjectId → Prop
  | none => True
  | some i => ∃ n, h.node i = some n

def Heap.Linked (h : Heap S) : Prop :=
  ∀ i n, h.node i = some n → h.Valid n.prototype

-- Strict reachability takes at least one prototype edge.
inductive Reach (h : Heap S) : ObjectId → ObjectId → Prop where
  | edge : h.node i = some n → n.prototype = some j → Reach h i j
  | step : h.node i = some n → n.prototype = some j → Reach h j k → Reach h i k

def Heap.Acyclic (h : Heap S) : Prop := ∀ i, ¬ Reach h i i

variable {h : Heap S} {i j : ObjectId}

theorem Heap.acyclic_of_rank (rank : ObjectId → Nat)
    (decreases : ∀ i j n, h.node i = some n → n.prototype = some j → rank j < rank i) :
    h.Acyclic := by
  have strict {i j} (path : Reach h i j) : rank j < rank i := by
    induction path with
    | edge node parent => exact decreases _ _ _ node parent
    | step node parent _ ih => exact Nat.lt_trans ih (decreases _ _ _ node parent)
  exact fun i loop => Nat.lt_irrefl _ (strict loop)

theorem Reach.valid (linked : h.Linked) (path : Reach h i j) : h.Valid (some j) := by
  induction path with
  | edge node parent => rw [← parent]; exact linked _ _ node
  | step _ _ _ ih => exact ih

-- Maintain a finite pool of available node identities. Every traversal
-- consumes one identity while retaining every strict descendant.
private def slots : Nat → List ObjectId
  | 0 => []
  | n+1 => n :: slots n

private theorem slots_length (n : Nat) : (slots n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem slots_mem {n i : Nat} (lt : i < n) : i ∈ slots n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with smaller|same
    · exact .tail _ (ih smaller)
    · subst i; exact .head _

private def remove (i : ObjectId) : List ObjectId → List ObjectId
  | [] => []
  | j :: rest => if j = i then rest else j :: remove i rest

private theorem remove_size {xs} (mem : i ∈ xs) :
    Nat.succ (remove i xs).length = xs.length := by
  induction xs with
  | nil => cases mem
  | cons j js ih =>
    rw [remove]
    split
    · rfl
    next ne => exact congrArg Nat.succ (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne)))

private theorem remove_keep {xs} (ne : j ≠ i) (mem : j ∈ xs) : j ∈ remove i xs := by
  induction xs with
  | nil => cases mem
  | cons k ks ih =>
    rw [remove]
    split
    next same =>
      subst k
      exact (List.mem_cons.mp mem).resolve_left ne
    · rcases List.mem_cons.mp mem with rfl|tail
      · exact .head _
      · exact .tail _ (ih tail)

private theorem fresh {seen : List ObjectId} (acyclic : h.Acyclic)
    (available : ∀ k, Reach h i k → k ∈ seen) (path : Reach h i j) :
    j ∈ remove i seen := by
  have ne : j ≠ i := by
    intro eq
    subst j
    exact acyclic i path
  exact remove_keep ne (available _ path)

private theorem search_pending (key : Key) (linked : h.Linked) (acyclic : h.Acyclic)
    (fuel : Nat) (valid : h.Valid (some i)) (remaining : List ObjectId)
    (here : i ∈ remaining) (available : ∀ j, Reach h i j → j ∈ remaining)
    (enough : remaining.length ≤ fuel) :
    ∃ out, Search h i key fuel out := by
  induction fuel generalizing i remaining with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    rw [empty] at here
    cases here
  | succ fuel ih =>
    obtain ⟨n,hit⟩ := valid
    cases own : n.own key with
    | some d => exact ⟨_,.own hit own⟩
    | none =>
      cases parent : n.prototype with
      | none => exact ⟨_,.missing hit own parent⟩
      | some j =>
        have edge := Reach.edge hit parent
        have less : (remove i remaining).length ≤ fuel := by
          apply Nat.le_of_succ_le_succ
          rw [remove_size here]
          exact enough
        obtain ⟨out,run⟩ := ih (edge.valid linked) _ (fresh acyclic available edge)
          (fun k tail => fresh acyclic available (.step hit parent tail)) less
        exact ⟨out,.parent hit own parent run⟩

variable {fuel : Nat} {base : ObjectId}

theorem search_total (key : Key) (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid (some base)) (enough : h.nodes.length ≤ fuel) :
    ∃ hit, Search h base key fuel hit := by
  have member {j} (ok : h.Valid (some j)) : j ∈ slots h.nodes.length := by
    obtain ⟨_,found⟩ := ok
    exact slots_mem (Heap.node_lt found)
  exact search_pending key linked acyclic fuel valid _
    (member valid) (fun _ path => member (path.valid linked)) (by rw [slots_length]; exact enough)

theorem get_total (call : Calls S) (key : Key) (receiver : Value)
    (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some base))
    (enough : h.nodes.length ≤ fuel) :
    ∃ out, get call h base key receiver fuel = some out := by
  obtain ⟨hit,found⟩ := search_total key linked acyclic valid enough
  exact ⟨_,get_iff.mp ⟨hit,found,read_iff.mpr rfl⟩⟩

def Heap.ValidReceiver (h : Heap S) : Value → Prop
  | .object id => h.Valid (some id)
  | _ => True

theorem writeData_total (key : Key) (value : Value) {receiver : Value}
    (valid : h.ValidReceiver receiver) :
    ∃ out, writeData h key value receiver = some out := by
  cases receiver with
  | object id =>
    obtain ⟨o,hit⟩ := valid
    cases own : o.own key with
    | none =>
      cases ext : o.extensible with
      | false => exact ⟨_,writeData_iff.mp (.closed hit own ext)⟩
      | true => exact ⟨_,writeData_iff.mp (.create hit own ext)⟩
    | some desc =>
      cases desc with
      | accessor => exact ⟨_,writeData_iff.mp (.accessor hit own)⟩
      | data _ writable =>
        cases writable with
        | false => exact ⟨_,writeData_iff.mp (.readonly hit own)⟩
        | true => exact ⟨_,writeData_iff.mp (.replace hit own)⟩
  | _ => exact ⟨_,rfl⟩

theorem writeDescriptor_total (call : Calls S) (key : Key) (value : Value)
    {receiver : Value} (valid : h.ValidReceiver receiver) (d : Option Descriptor) :
    ∃ out, writeDescriptor call h key value receiver d = some out := by
  cases d with
  | none => exact writeData_total key value valid
  | some d =>
    cases d with
    | data _ writable =>
      cases writable with
      | true => exact writeData_total key value valid
      | false => exact ⟨_,rfl⟩
    | accessor _ setter => cases setter <;> exact ⟨_,rfl⟩

theorem set_total (call : Calls S) (key : Key) (value : Value) {receiver : Value}
    (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some base))
    (recv : h.ValidReceiver receiver) (enough : h.nodes.length ≤ fuel) :
    ∃ out, set call h base key value receiver fuel = some out := by
  obtain ⟨hit,found⟩ := search_total key linked acyclic valid enough
  obtain ⟨out,written⟩ := writeDescriptor_total call key value recv (hit.map Found.descriptor)
  exact ⟨_,set_iff.mp ⟨hit,found,write_iff.mpr written⟩⟩

end JsProof.Objects
