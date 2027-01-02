import JModelIteratorThrownMethod
import JModelIteratorTrialWitness

/-!
Keep the historical constructor boundary and exact VM allocation separate. The field witness on the new receiver alone does not determine the older nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorClassFields (declare create declared boundary_iff Boundary)
open IteratorInnerThrow (Prepared setup)

def Allocate (fixed : Bool) (h : Memory) (c : ObjectId) (f : IteratorClosure.Field)
    (i : ObjectId) (t : Memory) :=
  if fixed then Ends (create c (some f)) h i t else Boundary h c (some f) i t

theorem preserve (ran : Allocate true h c field i t) : Allocate false h c field i t :=
  IteratorClassFields.preserve ran

theorem missing_constraint :
    ∃ (h : Memory) (c : ObjectId) (field : IteratorClosure.Field) (i : ObjectId) (t : Memory),
      Allocate false h c field i t ∧ ¬ Allocate true h c field i t :=
  ⟨_,_,_,_,_,boundary_iff.mpr IteratorTrial.Example.loose,IteratorTrial.Example.conflict.2.2⟩

def PreparedLayout (fixed : Bool) (f : IteratorClosure.Field) (l : Layout) (h : Memory) :=
  ∃ c t u z, Ends (declare (some f)) IteratorClosure.realm c t ∧
    Ends subclass t l.error u ∧ InnerClass u l.inner l.innerNext z ∧ Allocate fixed z c f l.outer h

theorem prepared : PreparedLayout false field l h ↔ Prepared field l h :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr IteratorClassFields.declared (and_congr IteratorThrown.declared
      (and_congr inner_iff boundary_iff))

theorem weaker (ok : PreparedLayout true field l h) : PreparedLayout false field l h := by
  obtain ⟨c,t,u,z,one,two,three,placed⟩ := ok
  exact ⟨c,t,u,z,one,two,three,preserve placed⟩

theorem layout_iff : PreparedLayout true field l h ↔ setup field = some (l,h) := by
  obtain ⟨outer,err,inner,method⟩ := l
  constructor
  · rintro ⟨c,t,u,z,one,two,three,placed⟩
    have made : Ends (create c (some field)) z outer h := placed
    rw [relation,Flow.Linear.runs_iff,IteratorClassFields.create_eq] at made
    rw [relation,Flow.Linear.runs_iff,IteratorClassFields.declare_eq] at one
    have second : IteratorInnerThrow.subclass t = some (err,u) := selected.mp two
    have third : IteratorInnerThrow.innerClass u = some (inner,method,z) := inner_checked.mp three
    rw [setup,one]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [second]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [third]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [made]
    rfl
  · intro ok
    unfold setup at ok
    obtain ⟨⟨c,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨e,u⟩,two,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨k,f,z⟩,three,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨i,b⟩,made,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨c,t,u,z,Flow.Linear.trace_iff.mpr ((IteratorClassFields.declare_eq _ _).trans one),
      selected.mpr two,inner_checked.mpr three,
      Flow.Linear.trace_iff.mpr ((IteratorClassFields.create_eq _ _ _).trans made)⟩

end JsProof.JSCert.Registered.IteratorThrown
