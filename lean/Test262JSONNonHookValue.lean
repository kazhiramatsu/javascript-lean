import ObjectRegExpAllocation
import Test262JSONStringify

/-! A regular expression literal containing a nonempty sequence of
ASCII letters has no flags, captures, assertions or escapes. Only its
ordinary property surface is observable in this fragment. The fresh
RegExp starts with a writable, hidden lastIndex initialized to +0. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONNonHook
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Atom where
  | scalar (literal : JSONDirect.Literal)
  | emptyArray
  | pattern (letters : Text)
  deriving Repr, Lean.ToExpr

def alpha (u : Nat) := (65 ≤ u && u ≤ 90) || (97 ≤ u && u ≤ 122)

def word (us : Text) := !us.isEmpty && us.all alpha

def rxProto := ModuleJSON.Data.initial.nodes.length
def start := (ModuleJSON.Data.initial.allocate (Reviver.fresh 0)).2

def build : Atom → Option (V × Store)
  | .scalar literal => do return (.primitive (← literal.eval),start)
  | .emptyArray =>
    let (i,h) := start.allocate ModuleJSON.Data.Shape.array.base
    some (.object i,h)
  | .pattern letters => do
    guard (word letters)
    let (i,h) := start.allocate (RegExpConstructor.complete rxProto)
    return (.object i,h)

theorem literal_shape {letters v h} (ok : build (.pattern letters) = some (v,h)) :
    letters ≠ [] ∧ (∀ u ∈ letters, alpha u = true) ∧
    ∃ i, v = .object i ∧
      h.node i = some (RegExpConstructor.complete rxProto) ∧
      (∀ setter, Objects.Set setter (start.allocate (RegExpConstructor.raw rxProto)).2 i
        RegExpExec.lastKey RegExpConstructor.zero (.object i) 1 (.normal true,h)) ∧
      JSONReviver.collect (RegExpConstructor.complete rxProto)
        (RegExpConstructor.complete rxProto).ownKeys = [] := by
  rw [build] at ok
  obtain ⟨_,gate,last⟩ := bind_some_iff.mp ok
  obtain ⟨nonempty,valid⟩ := Bool.and_eq_true_iff.mp (acceptedGuard gate)
  cases last
  refine ⟨?_,(Values.checked_all ..).mp valid,_,rfl,start.node_allocate _,?_,rfl⟩
  · intro bad
    rw [bad] at nonempty
    cases nonempty
  · intro setter
    exact RegExpConstructor.set_zero start rxProto setter 0

def ops (h : Store) : JSONSetup.Ops Unit where
  writer := JSONWriteHeap.world h
  boxedKey _ _ := none
  boxedSpace _ _ := none

def host (v : V) := (Reviver.fresh 0).put (.string JSONWrite.field) (.fresh v)

theorem unchanged {s : Store} {h i key v} (node : s.node i = some (host v)) :
    JSONWrite.Hook (ops h).writer key (.object i) s (.normal (.object i),s) := by
  have own : (host v).own (.string JSONWrite.field) = some (.fresh v) := Object.own_put _ _ _
  have size : ∃ n, s.nodes.length = n+1 := by
    cases s with
    | mk nodes extra =>
      cases nodes with
      | nil => cases node
      | cons x xs => exact ⟨xs.length,rfl⟩
  obtain ⟨n,eq⟩ := size
  have hit : Get JSONReviver.noGetters s i (.string JSONWrite.field) (.object i)
      s.nodes.length (.normal v,s) := by
    rw [eq]
    exact ⟨_,.own node own,.data⟩
  simp only [JSONWrite.Hook,JSONWrite.possibleHook]
  refine Reviver.Through.normal (a := v) (h := s) (Objects.get_iff.mp hit) ?_
  cases v <;> rfl

end JsProof.Test262.JSONNonHook
