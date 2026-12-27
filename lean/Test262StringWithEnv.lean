import ObjectCompoundEnv
import Test262StringSurfaceRead

/-! A sloppy with environment for an own locked length. Resolution
observes @@unscopables before creating the assignment reference.
No outer environment participates in the successful lookup. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringWith
open Objects
open Objects.Compound.Env
open StringScripts (World State getter)
open StringLocked (Locked)

def context : Context State :=
  ⟨Assignments.ascii "length",false,Symbols.Constant.unscopables.id,getter,
    fun _ _ => none,fun _ _ _ => none,fun h => (.undef,h)⟩

def mask := Key.symbol Symbols.Constant.unscopables.id

def Clear (h : World) (i : ObjectId) :=
  Search h i mask h.nodes.length none

variable {h : World} {i : ObjectId} {v : Objects.Value}

theorem length_found (ok : Locked h i Assign.lengthKey v) (clear : Clear h i) :
    Search h i Assign.lengthKey h.nodes.length (some ⟨i,.data v false false false⟩) := by
  have enough : 1 ≤ h.nodes.length := by
    unfold Clear at clear
    generalize h.nodes.length = n at clear ⊢
    cases clear <;> exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨_,node,own⟩ := ok
  exact Search.mono (.own node own) enough

theorem with_scope (ok : Locked h i Assign.lengthKey v) (clear : Clear h i)
    (outer : List Record) (rhs : Objects.Value) :
    Resolves context h (.object i true :: outer) (.normal (some (.object i true)),h) ∧
      write context h (.object i true) rhs = some (.normal (),h) := by
  have found := length_found ok clear
  have read : Get getter h i mask (.object i) h.nodes.length (.normal .undef,h) :=
    ⟨none,clear,.absent⟩
  have assigned : Set getter h i Assign.lengthKey rhs (.object i) h.nodes.length
      (.normal false,h) := ⟨_,found,.readonly⟩
  have key : Key.string context.name = Assign.lengthKey := rfl
  constructor
  · apply Resolves.found
    rw [has,key,found.run]
    change visible context h i = _
    have loaded : get context.calls h i (.symbol context.unscopables) (.object i)
        h.nodes.length = some (.normal .undef,h) := get_iff.mp read
    rw [visible,loaded]
    rfl
  · have saved : set context.calls h i Assign.lengthKey rhs (.object i)
        h.nodes.length = some (.normal false,h) := set_iff.mp assigned
    rw [write,putBinding,key,found.run,saved]
    rfl

theorem direct (ok : Locked h i Assign.lengthKey v) (rhs : Objects.Value) :
    Set getter h i Assign.lengthKey rhs (.object i) 1 (.normal false,h) ∧
    (set getter h i Assign.lengthKey rhs (.object i) 1).map (Compound.setResult false) =
      some (.normal (),h) ∧
    (set getter h i Assign.lengthKey rhs (.object i) 1).map (Compound.setResult true) =
      some (.typeError,h) := by
  have denied := ok.write getter rhs
  rw [set_iff.mp denied]
  exact ⟨denied,rfl,rfl⟩

end JsProof.Test262.StringWith
