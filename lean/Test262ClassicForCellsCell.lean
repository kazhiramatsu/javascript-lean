import Test262ForOfScopeFresh

/-!
CreatePerIterationEnvironment specialized to one queried binding. The current address is the next free slot in the append-only history. Writes to a live cell are visible through every closure with the same address. Copies archive it before later writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCells
open ForOf.Lexical (Address Answer Atom Body Closure Environment Memory globals load
  preserved sees_own)

structure Cell where
  history : Memory
  parent : Environment
  fixed : Bool
  value : Atom

def Cell.start (outer : Option Atom) (fixed : Bool) (initial : Atom) : Cell :=
  ⟨⟨.initialized (outer.getD .undef),[]⟩,if outer.isSome then globals else [],fixed,initial⟩

def Cell.env (c : Cell) := c.history.fresh c.parent c.fixed
def Cell.memory (c : Cell) := c.history.bind c.fixed c.value
def Cell.capture (c : Cell) : Closure := ⟨c.env,.returning⟩
def Cell.address (c : Cell) := AsyncNamedScope.get (none::c.capture.env)
def Cell.leave (c : Cell) := load c.memory c.parent

/-- Turn the current cell into a retained address only for let. -/
def Cell.copy (c : Cell) : Cell :=
  if c.fixed then c else {c with history := c.memory}

def Cell.write (c : Cell) (v : Atom) : Option Cell :=
  if c.fixed then none else some {c with value := v}

theorem live (c : Cell) : c.capture.invoke c.memory = some (.normal c.value) :=
  sees_own c.history c.parent c.fixed c.value [] c.history.outside

theorem live_write {c t : Cell} {v} (h : c.write v = some t) :
    c.capture.invoke t.memory = some (.normal v) ∧ c.address = t.address := by
  unfold Cell.write at h
  cases fixed : c.fixed with
  | true => rw [fixed] at h;cases h
  | false => rw [fixed] at h;cases h;exact ⟨live _,rfl⟩

theorem fresh {c : Cell} (h : c.fixed = false) :
    c.address ≠ c.copy.address ∧ c.copy.value = c.value ∧ c.copy.parent = c.parent := by
  rw [Cell.copy,h]
  refine ⟨?_,rfl,rfl⟩
  change some (Address.iteration c.history.locals.length) ≠
    some (Address.iteration c.memory.locals.length)
  intro equal
  have bad := Address.iteration.inj (Option.some.inj equal)
  simp only [Cell.memory,Memory.bind,List.length_append,List.length_cons,List.length_nil] at bad
  exact Nat.ne_of_lt (Nat.lt_succ_self _) bad

theorem immutable {c : Cell} (h : c.fixed = true) (v : Atom) :
    c.copy = c ∧ c.write v = none := by
  rw [Cell.copy,Cell.write,h]
  exact ⟨rfl,rfl⟩

theorem freezes {c : Cell} (mutable : c.fixed = false) (v : Atom) :
    c.capture.invoke {c.copy with value := v}.memory = some (.normal c.value) := by
  rw [Cell.copy,mutable]
  exact preserved (live c) false v

/-- All previously archived bindings retain their values, even after
assignments to the current cell or future environment copies. -/
inductive Advance : Cell → Cell → Prop
  | refl : Advance c c
  | copy : Advance c t → Advance c t.copy
  | write : Advance c t → t.write v = some u → Advance c u

theorem Advance.preserves {c t : Cell} (run : Advance c t) {f : Closure} {v}
    (ok : f.invoke c.history = some (.normal v)) : f.invoke t.history = some (.normal v) := by
  induction run with
  | refl => exact ok
  | @copy t _ ih =>
    rw [Cell.copy]
    split
    · exact ih
    · exact preserved ih _ _
  | write _ h ih =>
    unfold Cell.write at h
    split at h
    · cases h
    · cases h;exact ih

theorem retired {c t : Cell} (mutable : c.fixed = false) (run : Advance c.copy t) :
    c.capture.invoke t.memory = some (.normal c.value) := by
  apply preserved
  apply run.preserves
  rw [Cell.copy,mutable]
  exact live c

end JsProof.Test262.ClassicForCells
