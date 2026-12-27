import ObjectAssignment
import ObjectCompoundEnv

/-!
Simple assignment captures the environment reference before the RHS.
An unresolvable identifier remains unresolvable even if a later eval
changes the environments. The embedding supplies the ordinary Script
global for sloppy creation.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Assignment
open Values

namespace Env
open Compound (setResult)
open Compound.Env (Context Record Resolves resolve resolve_iff missing)

variable {S : Type}

def write (c : Context S) (global : ObjectId) (h : Heap S) (owner : Option Record)
    (v : Value) : Option (Outcome S Unit) :=
  match owner with
  | some r => Compound.Env.write c h r v
  | none =>
    if c.strict then missing c h else
      (set c.calls h global (.string c.name) v (.object global) h.nodes.length).map (setResult false)

abbrev Right (S : Type) := Heap S → Option Text → Option (Outcome S Value)

def actions (c : Context S) (global : ObjectId) (scope : List Record)
    (rhs : Right S) (anonymous := false) : Actions S (Option Record) where
  resolve h := resolve c h scope
  identifier _ := some c.name
  anonymous := anonymous
  rhs := rhs
  write := write c global

variable {c : Context S} {global : ObjectId} {scope : List Record} {rhs : Right S}
  {anonymous : Bool} {h t u w : Heap S} {v e : Value} {ref : Option Record}

theorem fixed (lhs : Resolves c h scope (.normal ref,t)) :
    Executes (actions c global scope rhs anonymous) h (.normal v,w) ↔
    ∃ u, rhs t (if anonymous then some c.name else none) = some (.normal v,u) ∧
      write c global u ref v = some (.normal (),w) := by
  rw [normal_iff]
  constructor
  · rintro ⟨_,_,_,hit,ran,put⟩
    cases Option.some.inj ((resolve_iff.mpr lhs).symm.trans hit)
    exact ⟨_,ran,put⟩
  · rintro ⟨_,ran,put⟩
    exact ⟨_,_,_,resolve_iff.mpr lhs,ran,put⟩

theorem before_missing (lhs : Resolves c h scope (.normal none,t))
    (bad : rhs t none = some (.throwValue e,u)) :
    run (actions c global scope rhs) h = some (.throwValue e,u) :=
  rhs_first (resolve_iff.mpr lhs) bad

theorem strict_missing (lhs : Resolves c h scope (.normal none,t))
    (strict : c.strict = true) (ok : rhs t none = some (.normal v,u))
    (error : c.referenceError u = (e,w)) :
    run (actions c global scope rhs) h = some (.throwValue e,w) := by
  refine write_thrown (resolve_iff.mpr lhs) ok ?_
  change write c global u none v = _
  rw [write,ite_eq_left strict,missing,error]

theorem implicit_global (lhs : Resolves c h scope (.normal none,t))
    (sloppy : c.strict = false) (ok : rhs t none = some (.normal v,u))
    {result : Bool} (set : Set c.calls u global (.string c.name) v (.object global)
      u.nodes.length (.normal result,w)) :
    run (actions c global scope rhs) h = some (.normal v,w) := by
  apply run_iff.mpr
  refine (fixed lhs).mpr ⟨_,ok,?_⟩
  rw [write,sloppy,set_iff.mp set]
  cases result <;> rfl

end Env

end JsProof.Objects.Assignment
