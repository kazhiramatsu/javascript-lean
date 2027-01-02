import FlowErrorBagPrepare
import FlowClassEnumeration
import Test262ErrorCreateCopy

/-!
The name array is dense. Its descriptor sequence determines its
contents, even though the old Created witness alone allows unrelated
nodes to follow the allocation. Obtain the exact heap separately from
the actual ordinary own-name enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCreateCopyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text Datum)
open Objects.Enumerate (Created onlyNames)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {k : Key} {s : Text}
  {f : Objects.Arrays.Factory S}
  {left right : List Objects.Value} {keys : List Key} {names : List Datum}

open Objects.Arrays (cells build literal)
open Objects.Enumerate (create run_iff ordinary)

theorem cells_injective {n : Nat}
    (same : cells n (left.map some) = cells n (right.map some)) : left = right := by
  induction left generalizing n right with
  | nil =>
    cases right with
    | nil => rfl
    | cons => cases same
  | cons v vs ih =>
    cases right with
    | nil => cases same
    | cons w ws =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      have descriptors : Objects.Descriptor.fresh v = Objects.Descriptor.fresh w :=
        (Prod.mk.inj head).2
      cases descriptors
      exact congrArg _ (ih tail)

theorem contents (a : Created f h left i t) (b : Created f h right i t) : left = right := by
  obtain ⟨u,node,l⟩ := a.shape
  obtain ⟨v,seen,r⟩ := b.shape
  cases Option.some.inj (node.symm.trans seen)
  rw [literal] at l r
  by_cases fits : (left.map some).length ≤ Objects.Arrays.maxLength
  · rw [ite_eq_left fits] at l
    by_cases good : (right.map some).length ≤ Objects.Arrays.maxLength
    · rw [ite_eq_left good] at r
      have built := Option.some.inj (l.trans r.symm)
      exact cells_injective (List.cons.inj (congrArg Objects.Object.properties built)).2
    · rw [ite_eq_right good] at r; cases r
  · rw [ite_eq_right fits] at l; cases l

def values : List Key → List Datum
  | [] => []
  | .symbol _ :: ks => values ks
  | .string x :: ks => .text x :: values ks

theorem strings (keys : List Key) :
    keys.filterMap onlyNames = (values keys).map Objects.Value.primitive := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | symbol => exact ih
    | string => exact congrArg _ ih

theorem decode (keys : List Key) :
    Objects.OwnNames.decode (keys.filterMap onlyNames) = some (values keys) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | symbol => exact ih
    | string x =>
      change (Objects.OwnNames.decode (ks.filterMap onlyNames)).map _ = _
      rw [ih]; rfl

def Result (factory : Objects.Arrays.Factory S) (input : Heap S) (id dest : ObjectId) (u : Heap S) :=
  ∀ call box, ∃ out, Objects.Enumerate.Enumerates (ordinary factory call box)
    input .names (.object id) out ∧ out.result = .normal dest ∧ out.heap = u

theorem allocated {obj : Objects.Object} (node : h.node i = some obj) (seen : Result f h i j t) :
    create f h (obj.ownKeys.filterMap onlyNames) = some (j,t) := by
  obtain ⟨out,observed,n,hp⟩ := seen (fun _ _ _ w => (.typeError,w)) Objects.Assign.noBox
  have done := run_iff.mpr observed
  rw [Objects.Enumerate.names node,Objects.Enumerate.observed] at done
  cases hit : create f h (obj.ownKeys.filterMap onlyNames) with
  | none => rw [hit] at done; cases done
  | some pair =>
    obtain ⟨id,u⟩ := pair
    rw [hit] at done; cases done
    cases n; cases hp; rfl

theorem recovered {obj : Objects.Object} (node : h.node i = some obj)
    (made : Created f h (names.map Objects.Value.primitive) j t)
    (observed : Result f h i j t) : names = values obj.ownKeys := by
  have stored := Objects.Enumerate.created (allocated node observed)
  have unique := contents made stored
  rw [strings] at unique
  clear made stored
  generalize values obj.ownKeys = ds at *
  induction names generalizing ds with
  | nil => cases ds <;> cases unique; rfl
  | cons x xs ih =>
    cases ds with
    | nil => cases unique
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj unique
      cases head
      exact congrArg _ (ih ys tail)

end JsProof.Test262.ErrorCreateCopyComposition
