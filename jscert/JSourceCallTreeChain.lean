import JSourceCallTreeContext

/-!
The unary fragment embeds without changing the compiled expression,
the accepted domain, or the concrete input returned on a difference.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

def chain {α : Type} (items : List α) : Tree α :=
  items.foldl (fun q p => .call p [q]) .input

theorem chain_snoc {α : Type} (xs : List α) (a : α) :
    chain (xs ++ [a]) = .call a [chain xs] := by
  rw [chain,List.foldl_append]
  rfl

theorem chain_term (ps : List Package) : expression (chain ps) = Nested.term ps := by
  induction ps using Nested.by_outer with
  | base => rfl
  | step ps p ih =>
    rw [chain_snoc,Nested.snoc,Nested.wrap,expression,operands,operands,ih]

theorem chain_value (ps : List Package) (x : Flow.Val) : value x (chain ps) = Pipe.apply ps x := by
  induction ps using Nested.by_outer with
  | base => rfl
  | step ps p ih =>
    rw [chain_snoc,Nested.apply_snoc,value,values,values,ih]
    rfl

theorem chain_form (ps : List Package) : form (chain ps) = some (Pipeline.form ps) := by
  apply Decidable.byContradiction
  intro neq
  apply separates neq
  rw [← normal,chain_value,Pipeline.normal]
  rfl

theorem chain_raw (ps : List Package) : raw (chain ps) = chain (ps.map Package.text) := by
  induction ps using Nested.by_outer with
  | base => rfl
  | step ps p ih =>
    rw [List.map_append,List.map_singleton,chain_snoc,chain_snoc,raw,spellings,spellings,ih]

theorem chain_valid (ok : Nested.Names ps) : Valid (chain ps) := by
  induction ps using Nested.by_outer with
  | base => trivial
  | step ps p ih =>
    rw [chain_snoc]
    exact ⟨ok p (List.mem_append_right _ (.head _)),(by decide : 1 ≤ 10^10),
      ih (fun q mem => ok q (List.mem_append_left _ mem)),trivial⟩

theorem chain_read (parsed : Nested.parse texts = some ps) :
    parse (chain texts) = some (chain ps) := by
  obtain ⟨eq,_,_,valid⟩ := Nested.binding parsed
  exact parse_iff.mpr ⟨by rw [eq,chain_raw],chain_valid valid⟩

theorem chain_rejected (mem : source ∈ texts) (bad : read source = none) :
    Rejected (chain texts) := by
  obtain ⟨before,rest,eq⟩ := List.append_of_mem mem
  rw [eq]
  unfold chain
  rw [List.foldl_append,List.foldl_cons]
  have base : Rejected (.call source [chain before]) := by
    exact (none_iff _).mp ((call_none_iff _ _).mpr (.inl bad))
  clear eq
  suffices ∀ q, Rejected q → Rejected (rest.foldl (fun t p => .call p [t]) q) from this _ base
  induction rest with
  | nil => exact fun _ h => h
  | cons a as ih => exact fun _ h => ih _ (.operand (.head _) h)

theorem chain_parse (texts : List String) :
    parse (chain texts) = (Nested.parse texts).map chain := by
  cases h : Nested.parse texts with
  | some ps => exact chain_read h
  | none =>
    have off : Nested.compare texts [] = none := by
      unfold Nested.parse at h
      unfold Nested.compare
      split at h
      · rw [Pipeline.compare,h]
        split <;> rfl
      · next long => simp [long]
    obtain ⟨src,mem,bad⟩ := (Nested.none_iff _ _).mp off
    rw [List.append_nil] at mem
    exact (chain_rejected mem ((read_none_iff _).mpr bad)).none

theorem chain_compile (texts : List String) : compile (chain texts) = Nested.compile texts := by
  rw [compile,chain_parse,Nested.compile]
  cases Nested.parse texts with
  | none => rfl
  | some ps => exact congrArg some (chain_term ps)

theorem chain_decision (ps qs : List Package) :
    decidePair (chain ps) (chain qs) = Pipeline.decidePair ps qs := by
  simp only [decidePair,chain_form,Option.some.injEq,Pipeline.decidePair,test,Pipeline.probe]

theorem chain_compare (xs ys : List String) :
    compare (chain xs) (chain ys) = Nested.compare xs ys := by
  rw [compare,chain_parse,chain_parse,Nested.compare,Nested.parse,Nested.parse,Pipeline.compare]
  cases Nested.fits xs <;> cases Nested.fits ys <;> cases Pipe.parse xs <;> cases Pipe.parse ys <;>
    first | rfl | exact congrArg some (chain_decision _ _)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.chain_snoc
#print axioms JsProof.JSCert.Source.CallTree.chain_term
#print axioms JsProof.JSCert.Source.CallTree.chain_value
#print axioms JsProof.JSCert.Source.CallTree.chain_form
#print axioms JsProof.JSCert.Source.CallTree.chain_raw
#print axioms JsProof.JSCert.Source.CallTree.chain_valid
#print axioms JsProof.JSCert.Source.CallTree.chain_read
#print axioms JsProof.JSCert.Source.CallTree.chain_rejected
#print axioms JsProof.JSCert.Source.CallTree.chain_parse
#print axioms JsProof.JSCert.Source.CallTree.chain_compile
#print axioms JsProof.JSCert.Source.CallTree.chain_decision
#print axioms JsProof.JSCert.Source.CallTree.chain_compare
