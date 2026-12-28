import Test262AnnexForInWalk

/-!
The two permitted shapes are total. The deterministic walk supplies the exact key sequence and exact same terminal state in both directions, so no test relies on exhaustion or on an unconstrained choice of enumeration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexForIn
open Objects (Heap)
open Objects.ForIn (Walk start)
open Values (Text)
open GeneratorMeta (ascii)

def names (nonempty : Bool) : List Text :=
  if nonempty then [ascii "a",ascii "b",ascii "c"] else []

def lastHeap (p : Form) : Heap Locals :=
  if p.nonempty then
    let visit := next p.countBody
    visit (ascii "c") (visit (ascii "b") (visit (ascii "a") (prepare p)))
  else prepare p

theorem covered (p : Form) :
    enumerate p = some (names p.nonempty,lastHeap p) := by
  obtain ⟨i,c,n,b⟩ := p
  cases n
  · rfl
  · cases b
    · rfl
    · cases i <;> cases c <;> rfl

theorem exact_result (p : Form) : Result p (names p.nonempty) (lastHeap p) :=
  finished (covered p)

theorem result_iff {p ks t} :
    enumerate p = some (ks,t) ↔ Result p ks t := by
  constructor
  · exact finished
  · intro r
    obtain ⟨rfl,rfl⟩ := (exact_result p).walk.deterministic r.walk
    exact covered p

theorem empty_retains (p : Form) (empty : p.nonempty = false) :
    (lastHeap p).extra.current = seeded p.seed := by
  rw [(exact_result p).last,empty]
  rfl

theorem iteration_count (p : Form) (count : p.countBody = true) :
    (lastHeap p).extra.iterations = (if p.nonempty then 3 else 0) := by
  rw [(exact_result p).iterations,count]
  cases p.nonempty <;> rfl

end JsProof.Test262.AnnexForIn
