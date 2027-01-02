import JSourceCallOrderPath

/-!
The paths of calls are precisely the entries of the address table.
The same path cannot arise from two labels. The correspondence
preserves every argument position when source spellings are restored.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open CallVisit
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

variable {α : Type} {path : List Nat}

theorem spellings_at (args : List Code) (i : Nat) :
    (spellings args)[i]? = args[i]?.map raw := by
  induction args generalizing i with
  | nil => cases i <;> rfl
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem raw_at (q : Code) (path : List Nat) :
    atPath (raw q) path = (atPath q path).map raw := by
  induction path generalizing q with
  | nil => rw [root_path,root_path]; rfl
  | cons i rest ih =>
    cases q with
    | input => rw [raw,leaf_path,leaf_path]; rfl
    | call p args =>
      rw [raw,call_path,call_path,spellings_at]
      cases args[i]? with
      | none => rfl
      | some child => exact ih child

theorem positions :
    (∀ q : Tree α, ∀ path, path ∈ addresses q ↔ ∃ f args, atPath q path = some (.call f args)) ∧
    (∀ args : List (Tree α), ∀ i path, (i,path) ∈ childPaths args ↔
      ∃ f xs, (args[i]?.bind (fun q => atPath q path)) = some (.call f xs)) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · intro path
    cases path <;> simp [addresses,root_path,leaf_path]
  · intro p args ih path
    cases path with
    | nil => simp [addresses,root_path]
    | cons i rest =>
      rw [call_path,← ih,addresses]
      simp [deeper]
  · intro i path
    simp [childPaths]
  · intro t args first tail i path
    cases i with
    | zero =>
      simpa [childPaths,shift] using first path
    | succ i =>
      simpa [childPaths,shift] using tail i path

theorem no_duplicates :
    (∀ q : Tree α, (addresses q).Nodup) ∧
    (∀ args : List (Tree α), (childPaths args).Nodup) := by
  refine mutual_induction .nil ?_ .nil ?_
  · intro p args ih
    rw [addresses,List.nodup_cons]
    refine ⟨by simp [deeper],List.pairwise_map.mpr (ih.imp ?_)⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ ne same
    have ⟨e,f⟩ := List.cons.inj same
    exact ne (Prod.ext e f)
  · intro q args first tail
    rw [childPaths,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (first.imp ?_),List.pairwise_map.mpr (tail.imp ?_),?_⟩
    · exact fun ne eq => ne (Prod.mk.inj eq).2
    · rintro ⟨a,b⟩ ⟨c,d⟩ ne eq
      obtain ⟨e,f⟩ := Prod.mk.inj eq
      exact ne (Prod.ext (Nat.succ.inj e) f)
    · intro a l b r
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
      exact fun same => Nat.noConfusion (Prod.mk.inj same).1

theorem path_injective {tree : Tree α}
    (l : pathFor tree i = some path) (r : pathFor tree j = some path) : i = j := by
  cases i with
  | zero => cases l
  | succ i =>
    cases j with
    | zero => cases r
    | succ j =>
      rw [pathFor,List.getElem?_eq_some_iff] at l r
      obtain ⟨hi,a⟩ := l
      obtain ⟨hj,b⟩ := r
      exact congrArg Nat.succ (((no_duplicates.1 tree).getElem_inj).mp (a.trans b.symm))

theorem has_label (tree : Tree α) (path : List Nat) :
    (∃ id, pathFor tree id = some path) ↔ ∃ p args, atPath tree path = some (.call p args) := by
  rw [← positions.1,List.mem_iff_getElem?]
  constructor
  · rintro ⟨_|id,eq⟩
    · cases eq
    · exact ⟨_,eq⟩
  · exact fun ⟨i,eq⟩ => ⟨i+1,eq⟩

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.spellings_at
#print axioms JsProof.JSCert.Source.CallOrder.raw_at
#print axioms JsProof.JSCert.Source.CallOrder.positions
#print axioms JsProof.JSCert.Source.CallOrder.no_duplicates
#print axioms JsProof.JSCert.Source.CallOrder.path_injective
#print axioms JsProof.JSCert.Source.CallOrder.has_label
