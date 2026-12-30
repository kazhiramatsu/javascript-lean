import ObjectIntlCollatorSortOrder

/-!
Different comparison callbacks can return different numbers
without affecting sorting. A quantified pairwise agreement on the
original dense input suffices for every later permutation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open ArraySort (Ordered Keyer Entry decorate sorted_iff ordered decorated)

def Agrees (o p : Order) (domain : List Value) :=
  ∀ x ∈ domain, ∀ y ∈ domain, le o x y = le p x y

variable {o p : Order} {domain xs ys : List Value}

theorem Agrees.same (o : Order) (domain) : Agrees o o domain :=
  fun _ _ _ _ => rfl

theorem Agrees.rank_eq (agree : Agrees o p domain)
    (mem : ∀ a ∈ xs, a ∈ domain) {x} (given : x ∈ domain) :
    rank o x xs = rank p x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have eq : less o y x = less p y x := congrArg Bool.not (agree _ given _ (mem _ (.head _)))
    rw [rank,rank,eq,ih (fun _ hit => mem _ (.tail _ hit))]

def Sorted (o : Order) (domain xs ys : List Value) := Ordered (key o domain) xs ys

theorem agree_key (agree : Agrees o p domain) {x} (mem : x ∈ domain) :
    key o domain x = key p domain x := by
  rw [key,key,rating,rating,agree.rank_eq (fun _ h => h) mem]

theorem decorations (agree : Agrees o p domain) (mem : ∀ x ∈ xs, x ∈ domain)
    (i : Nat) : decorate (key o domain) i xs = decorate (key p domain) i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [decorate,decorate,agree_key agree (mem _ (.head _)),
      ih (fun _ m => mem _ (.tail _ m))]

theorem transfer (hit : Sorted o domain xs ys)
    (perm : xs.Perm domain) (agree : Agrees o p domain) : Sorted p domain xs ys := by
  obtain ⟨es,us,formed,good,items⟩ := hit
  rw [decorations agree (fun _ m => perm.mem_iff.mp m)] at formed
  exact ⟨es,us,formed,good,items⟩

theorem existsEntry (o : Order) (domain xs : List Value) (i) :
    ∃ es, decorate (key o domain) i xs = some es := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨es,tail⟩ := ih (i+1)
    refine ⟨⟨rating o domain x,i,x⟩::es,?_⟩
    rw [decorate,tail]
    rfl

theorem existsSort (o : Order) (domain xs : List Value) : ∃ ys, Sorted o domain xs ys := by
  obtain ⟨es,ok⟩ := existsEntry o domain xs 0
  exact ⟨_,es,_,ok,ordered (decorated ok).2.1,rfl⟩

theorem unique {zs} (a : Sorted o domain xs ys) (b : Sorted p domain xs zs)
    (perm : xs.Perm domain) (agree : Agrees o p domain) : ys = zs :=
  Ordered.unique (transfer a perm agree) b

end JsProof.Objects.Intl.CollatorSort
