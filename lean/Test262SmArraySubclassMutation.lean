import Test262SmArraySubclassPush

/-!
A full exact-count push loop, an ordinary non-indexed write on its first instance and a further push preserving that instance and its new field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


def Action (i : Nat) (h t : Store) :=
  ∃ o, Pushed h o i ∧ t = commit h o i

variable {c : String} {n : Nat} {h : Store} {o : Object}

theorem fill (c : String) (n : Nat) (small : n ≤ Arrays.maxLength) :
    ∃ h, Rounds n Action 0 n (initial c) h ∧ Live c none h n := by
  suffices ∀ i k h, i+k = n → Live c none h i →
      ∃ t, Rounds n Action i k h t ∧ Live c none t n from
    this 0 n _ (Nat.zero_add n) (begin c)
  intro i k
  induction k generalizing i with
  | zero =>
    intro t eq ok
    have eq' : i = n := eq
    subst i
    have safe : n ≤ 2^53 := Nat.le_trans small (by decide)
    exact ⟨_,.stop ((Values.Number.natural_lt safe safe).trans
      (decide_eq_false (Nat.lt_irrefl n))),ok⟩
  | succ k ih =>
    intro t eq ok
    have update : i+1+k = n := by rw [Nat.add_assoc,Nat.add_comm 1];exact eq
    have lt : i < n := update ▸ Nat.le_add_right (i+1) k
    have room := Nat.lt_of_lt_of_le lt small
    obtain ⟨⟨a,ready⟩,size⟩ := ok
    obtain ⟨u,rest,last⟩ := ih (i+1) (commit t a i) update
      ⟨⟨_,ready.advance size room (.inl rfl)⟩,pushed_size _ _ _ size⟩
    exact ⟨u,.step (SmClassLoop.advance lt (Nat.le_trans small (by decide)))
      ⟨a,ready.pushed size room,rfl⟩ rest,last⟩

def changed (h : Store) (v : V) := h.setNode 13 (inner (some v) 0)

structure Tagged (h : Store) (v : V) : Prop where
  receiver : Get deny h 12 (indexKey 0) (.object 12) 1 (.normal (.object 13),h)
  original : h.node 13 = some (image 10 1)
  vacant : Search h 13 field 4 none
  ordinary : field ≠ lengthKey ∧ field.arrayIndex = none
  write : Arrays.writeElement (image 10 1) 1 true field v = (true,inner (some v) 0)
  read : Get deny (changed h v) 13 field (.object 13) 1 (.normal v,changed h v)

theorem Roster.tag (r : Roster c none h o n) (pos : 0 < n) (v : V) :
    Tagged h v ∧ Roster c (some v) (changed h v) o n := by
  have first : h.node 13 = some (image 10 1) := r.row 0 pos
  have saved := Heap.node_setNode first (inner (some v) 0)
  constructor
  · refine ⟨r.atIndex pos,first,?_,⟨by decide,rfl⟩,rfl,⟨_,.own saved rfl,.data⟩⟩
    exact .parent first rfl rfl (.parent r.stable.proto rfl rfl
      (.parent r.stable.arrays rfl rfl (.missing r.stable.root rfl rfl)))
  · refine ⟨r.stable.changed (by decide : 12 ≤ 13) _,
      (Heap.node_setNode_other h (by decide : 12 ≠ 13) _).trans r.node,r.dense,r.bound,?_⟩
    intro i lt
    cases i with
    | zero => exact saved
    | succ i =>
      have distinct : idAt (i+1) ≠ 13 := Ne.symm (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.zero_lt_succ i) 13))
      rw [changed,Heap.node_setNode_other _ distinct]
      exact r.row _ lt

theorem edited (ok : Live c none h n) (pos : 0 < n) (room : n < Arrays.maxLength) (v : V) :
    Tagged h v ∧ ∃ u, Action n (changed h v) u ∧ Live c (some v) u (n+1) ∧
      Get deny u 13 field (.object 13) 1 (.normal v,u) := by
  obtain ⟨⟨a,r⟩,size⟩ := ok
  obtain ⟨did,after⟩ := r.tag pos v
  have id : (changed h v).nodes.length = idAt n := by
    unfold changed Heap.setNode
    dsimp only
    rw [List.length_set,size]
  have last := after.advance id room (.inr pos)
  exact ⟨did,_,⟨_,after.pushed id room,rfl⟩,⟨⟨_,last⟩,pushed_size _ _ _ id⟩,
    ⟨_,.own (last.row 0 (Nat.zero_lt_succ n)) rfl,.data⟩⟩

end JsProof.Test262.SmArraySubclass
