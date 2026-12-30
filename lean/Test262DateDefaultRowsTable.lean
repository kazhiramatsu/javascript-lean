import Test262DateDefaultRowsConverts

/-! The home-realm dictionary stores the display text as a normal own string key. The full date starts with M, so neither numeric own key nor a property of Object.prototype is shadowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

inductive Table where
  | empty (stamp : Nat)
  | numbered (eight nine stamp : Nat)
  deriving Lean.ToExpr

def Table.stampValue : Table → Nat
  | .empty n | .numbered _ _ n => n

def blank : Object := {prototype:=some Origin.home.obj}

def Table.literal : Table → Object
  | .empty _ => blank
  | .numbered a b _ =>
    (blank.put (key "8") (.fresh (num a))).put (key "9") (.fresh (num b))

def initialBook (b : Table) := (initial.heap.allocate b.literal).2
def stampKey (h : Host) := Key.string h.ds
def finalBook (h : Host) (b : Table) :=
  (initialBook b).setNode 19 (b.literal.put (stampKey h) (.fresh (num b.stampValue)))

theorem distinct (h : Host) :
    key "8" ≠ stampKey h ∧ key "9" ≠ stampKey h ∧ key "__proto__" ≠ stampKey h := by
  exact ⟨(by intro e; cases e),(by intro e; cases e),(by intro e; cases e)⟩

theorem stored (h : Host) (b : Table) :
    ∀ call, Set call (initialBook b) 19 (stampKey h) (num b.stampValue) (.object 19) 2
      (.normal true,finalBook h b) := by
  cases b <;> exact fun _ => set_iff.mpr rfl

def Located (m : H) (k : Key) (n : Nat) :=
  Search m 19 k 1 (some ⟨19,.fresh (num n)⟩) ∧
  ∀ call, Get call m 19 k (.object 19) 1 (.normal (num n),m)

theorem found {m : H} {k : Key} {n : Nat} {a : Object} (node : m.node 19 = some a)
    (own : a.own k = some (.fresh (num n))) : Located m k n :=
  ⟨.own node own,fun _ => ⟨_,.own node own,.data⟩⟩

theorem stamped (h : Host) (b : Table) :
    Located (finalBook h b) (stampKey h) b.stampValue :=
  found (Heap.node_setNode (initial.heap.node_allocate b.literal) _) (Object.own_put _ _ _)

theorem eight (h : Host) (a b n : Nat) :
    Located (finalBook h (.numbered a b n)) (key "8") a := by
  apply found (Heap.node_setNode (initial.heap.node_allocate (Table.numbered a b n).literal) _)
  rw [Object.own_put_other _ (distinct h).1]
  rfl

theorem nine (h : Host) (a b n : Nat) :
    Located (finalBook h (.numbered a b n)) (key "9") b := by
  apply found (Heap.node_setNode (initial.heap.node_allocate (Table.numbered a b n).literal) _)
  rw [Object.own_put_other _ (distinct h).2.1]
  rfl

def filled (h : Host) (b : Table) :=
  b.literal.put (stampKey h) (.fresh (num b.stampValue))

def joined (h : Host) (b : Table) : Frame := ⟨h,filled h b⟩

theorem frame (h : Host) (b : Table) (o : Origin) (c : Change) :
    (start (joined h b)).heap = finalBook h b ∧
    (area (joined h b) o c).node 19 = some (filled h b) ∧
    (area (joined h b) o c).node 20 ≠ none := by
  cases c <;> exact ⟨rfl,rfl,by intro bad; cases bad⟩

theorem preserved {h : Host} {b k n} (hit : Located (finalBook h b) k n)
    (o : Origin) (c : Change) : Located (area (joined h b) o c) k n := by
  have left := hit.1
  have own := left.owner
  obtain ⟨ob,node,desc⟩ := own
  have init : (finalBook h b).node 19 = some (filled h b) := rfl
  cases Option.some.inj (node.symm.trans init)
  exact found (frame h b o c).2.1 desc

def single (label : Text) (n : Nat) :=
  (initial.heap.allocate (blank.put (.string label) (.fresh (num n)))).2

theorem named (label : Text) (n : Nat) :
    Located (single label n) (.string label) n :=
  found (initial.heap.node_allocate _) (Object.own_put _ _ _)

end JsProof.Test262.DateDefaultRows
