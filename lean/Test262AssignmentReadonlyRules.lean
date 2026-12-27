import Test262AssignmentReadonlyRealm

/-!
Derive the failed ordinary Set without conflating it with an abrupt
callback. Strict mode turns the refusal into TypeError. In sloppy code
the expression returns the RHS and preserves the original heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentReadonly
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

def call : Calls State := CompoundAccess.plain.calls

def Frame.actions (strict : Bool) (v : V) (f : Frame) :=
  Objects.Assignment.Property.actions CompoundAccess.plain strict
    (constant (.object f.receiver)) (constant (.primitive (.text f.name))) (constant v)

def result (strict : Bool) (v : V) : Objects.Completion V :=
  if strict then .typeError else .normal v

variable {f : Frame} {v : V} {strict : Bool}

theorem Frame.Locked.get (ok : f.Locked) :
    Get call f.start f.receiver f.property (.object f.receiver) f.start.nodes.length
      (.normal f.value,f.start) := ⟨_,ok,.data⟩

theorem Frame.Locked.failed (ok : f.Locked) (rhs : V) :
    Set call f.start f.receiver f.property rhs (.object f.receiver) f.start.nodes.length
      (.normal false,f.start) := ⟨_,ok,.readonly⟩

theorem Frame.Locked.unchanged (ok : f.Locked) (strict : Bool) (rhs : V) :
    Objects.Assignment.Executes (f.actions strict rhs) f.start (result strict rhs,f.start) := by
  have refused : Objects.Assignment.Property.Written CompoundAccess.plain strict f.start
      (.object f.receiver,.primitive (.text f.name)) rhs
      (Objects.Compound.setResult strict (Objects.Completion.normal false,f.start)) :=
    .normal rfl (.normal rfl ⟨_,ok.failed rhs,rfl⟩)
  cases strict with
  | false =>
    exact Objects.Assignment.Property.success.mpr ⟨_,_,_,_,_,rfl,rfl,rfl,refused⟩
  | true =>
    apply Objects.Assignment.run_iff.mp
    exact Objects.Assignment.write_failed rfl rfl (Objects.Assignment.Property.write_iff.mpr refused)

theorem Frame.Locked.inherited (ok : f.Locked) (different : f.owner ≠ f.receiver) :
    ∃ o, f.start.node f.receiver = some o ∧ o.own f.property = none := by
  unfold Frame.Locked at ok
  generalize f.start.nodes.length = fuel at ok
  generalize f.owner = owner at ok different
  generalize f.receiver = receiver at ok different ⊢
  cases ok with
  | own => exact False.elim (different rfl)
  | parent node empty _ _ => exact ⟨_,node,empty⟩

theorem Frame.Locked.readback (ok : f.Locked) {h : World} {status : Objects.Completion V}
    (ran : Objects.Assignment.Executes (f.actions strict v) f.start (status,h)) :
    status = result strict v ∧ h = f.start ∧
    Get call h f.receiver f.property (.object f.receiver) h.nodes.length (.normal f.value,h) := by
  have eq := ran.unique (ok.unchanged strict v)
  cases eq
  exact ⟨rfl,rfl,ok.get⟩
end JsProof.Test262.AssignmentReadonly
