import Test262IteratorProposalArrays

/-! Split replay of the same ordered query list. The snapshots are
untrusted. A successful cut certifies equality of the entire Store,
including old object identities, cursor histories and symbol pools. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalArrays.Slices
open Objects
open Values (Datum)
open IteratorTrace (data save)

structure Mark where
  nodes : List Object
  cursors : List (ObjectId × List Datum)
  symbols : Symbols.Pool
  named : List (String × Objects.Value)
  deriving Lean.ToExpr

def snapshot (s : Store) : Mark :=
  ⟨s.heap.nodes.drop initial.heap.nodes.length,(data s.heap).sequences,s.symbols,s.named⟩

def restore (m : Mark) : Store :=
  let h := {initial.heap with nodes := initial.heap.nodes ++ m.nodes}
  ⟨save h {(data h) with sequences := m.cursors},m.symbols,m.named⟩

def width := 3

def propose : Nat → Store → List Query → Option (List Mark)
  | 0,h,[] => some [snapshot h]
  | 0,_,_ => none
  | n+1,h,xs => do
    let t ← run h (xs.take width)
    return snapshot h :: (← propose n t (xs.drop width))

def suggest (p : Program) : Option (List Mark) := do
  let h ← declarations initial p.declarations
  propose 8 h p.queries

def point (ms : List Mark) (n : Nat) : Store :=
  restore ((ms.drop n).headD ⟨[],[],[],[]⟩)

def pending (p : Program) : Nat → List Query
  | 0 => p.queries
  | n+1 => (pending p n).drop width

def Part (p : Program) (ms : List Mark) (n : Nat) :=
  run (point ms n) ((pending p n).take width) = some (point ms (n+1))

theorem stitch {s t u : Store} {xs : List Query} {n : Nat}
    (a : run s (xs.take n) = some t) (b : run t (xs.drop n) = some u) :
    run s xs = some u := by
  induction n generalizing s xs with
  | zero => cases a; exact b
  | succ n ih =>
    cases xs with
    | nil => cases a; exact b
    | cons q qs =>
      obtain ⟨v,ran,tail⟩ := Assign.bind_some_iff.mp a
      exact Assign.bind_some_iff.mpr ⟨v,ran,ih tail b⟩

theorem join {p : Program} {ms : List Mark} {n : Nat} {u : Store}
    (a : Part p ms n) (b : run (point ms (n+1)) (pending p (n+1)) = some u) :
    run (point ms n) (pending p n) = some u :=
  stitch (n := width) a b

theorem checked {p : Program} (ms : List Mark)
    (setup : declarations initial p.declarations = some (point ms 0))
    (a : Part p ms 0) (b : Part p ms 1) (c : Part p ms 2) (d : Part p ms 3)
    (e : Part p ms 4) (f : Part p ms 5) (g : Part p ms 6) (h : Part p ms 7)
    (endOfQueries : pending p 8 = []) : check p = true := by
  have last : run (point ms 8) (pending p 8) = some (point ms 8) := by
    rw [endOfQueries]; rfl
  have all : run (point ms 0) p.queries = some (point ms 8) :=
    join a (join b (join c (join d (join e (join f (join g (join h last)))))))
  unfold check execute
  rw [setup]
  change (run (point ms 0) p.queries).isSome = true
  rw [all]
  rfl

end JsProof.Test262.IteratorProposalArrays.Slices
