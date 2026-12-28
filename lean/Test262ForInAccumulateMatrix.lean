import Test262ForInAccumulateDeletion

/-!
The outer and inner identifiers are distinct. The selected row
is an ordinary data field. Re-reading the row during enumeration
preserves its identity because the body mutates only the accumulator
and inner index. No getters or aliasing writes are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving Lean.ToExpr

abbrev Row := Four Nat
abbrev Matrix := Four Row

def node (name : String) (row : Row) :=
  ForInOrder.literal {prototype := some 5}
    [(ascii (name ++ "a"),num row.a),(ascii (name ++ "b"),num row.b),
     (ascii (name ++ "c"),num row.c),(ascii (name ++ "d"),num row.d)]

def matrix (rows : Matrix) : Heap State :=
  let root := ForInOrder.literal {prototype := some 5}
    [(ascii "a",.object 1),(ascii "b",.object 2),(ascii "c",.object 3),(ascii "d",.object 4)]
  ⟨[root,node "a" rows.a,node "b" rows.b,node "c" rows.c,node "d" rows.d,{}],{}⟩

def nested : Body State := fun k h => do
  let .object id ← fetch h 0 k | none
  let r ← ForInReturn.run (visit id true) [] 8 .undef h (start id)
  pure (r.exit,r.heap)

theorem still_reads {h t : Heap State} (same : t.nodes = h.nodes) (base : Nat) (k : Text) :
    fetch t base k = fetch h base k := by
  obtain ⟨tn,ts⟩ := t
  obtain ⟨hn,hs⟩ := h
  change tn = hn at same
  cases same
  unfold fetch
  have searchSame : Objects.search (⟨tn,ts⟩ : Heap State) base (.string k) 3 =
      Objects.search (⟨tn,hs⟩ : Heap State) base (.string k) 3 := by
    suffices eq : ∀ (fuel i : Nat), Objects.search (⟨tn,ts⟩ : Heap State) i (.string k) fuel =
        Objects.search (⟨tn,hs⟩ : Heap State) i (.string k) fuel from eq 3 base
    intro fuel i
    induction fuel generalizing i with
      | zero => rfl
      | succ n ih =>
        rw [Objects.search,Objects.search]
        have eq : (⟨tn,ts⟩ : Heap State).node i = (⟨tn,hs⟩ : Heap State).node i := rfl
        rw [eq]
        cases (⟨tn,hs⟩ : Heap State).node i with
        | none => rfl
        | some obj =>
          dsimp only
          cases obj.own (.string k) with
          | some => rfl
          | none =>
            dsimp only
            cases obj.prototype with
            | none => rfl
            | some j => exact ih j
  rw [searchSame]

theorem inner {k h e t} (ok : nested k h = some (e,t)) :
    ∃ id n r, fetch h 0 k = some (.object id) ∧ n ≤ 8 ∧
      Trace (visit id true) [] n .undef h (start id) r ∧
      r.exit = e ∧ r.heap = t ∧ t.nodes = h.nodes ∧ fetch t 0 k = some (.object id) := by
  obtain ⟨obj,field,ok⟩ := Objects.ForIn.unpack ok
  cases obj with
  | primitive | symbol => cases ok
  | object id =>
    obtain ⟨result,run,ok⟩ := Objects.ForIn.unpack ok
    cases ok
    obtain ⟨n,le,w⟩ := ForInReturn.run_iff.mp run
    have stable := (ForInEval.carry w).1
    exact ⟨id,n,result,field,le,w,rfl,rfl,stable,(still_reads stable 0 k).trans field⟩

end JsProof.Test262.ForInAccumulate
