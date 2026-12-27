import ObjectAssignmentProperty
import ObjectPrototypeAPI

/-!
SuperProperty in an initialized class method, ECMA-262 (2025)
§§13.3.7.1–3 and 6.2.5.6. The caller supplies the actual this binding
and an ordinary home object. GetSuperBase observes its prototype after
the computed index expression. PutValue uses strict assignment and a
receiver distinct from that base.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Assignment
open Values

namespace Super
open Compound (Flow chain chain_iff setResult)
open Compound.Property (Hooks Expression Raw)
variable {S : Type}

def resolve (home : ObjectId) (index : Expression S) (h : Heap S) : Option (Outcome S Raw) :=
  chain (index h) fun k t => do
    let o ← t.node home
    return (.normal (Prototypes.encode o.prototype,k),t)

def write (hooks : Hooks S) (receiver : Value) (h : Heap S) (raw : Raw) (v : Value) :
    Option (Outcome S Unit) :=
  chain (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    chain (Compound.Property.key hooks t raw.2) fun k u =>
      (Objects.set hooks.calls u obj k v receiver u.nodes.length).map (setResult true)

def actions (hooks : Hooks S) (home : ObjectId) (receiver : Value) (index rhs : Expression S) :
    Actions S Raw where
  resolve := resolve home index
  rhs h _ := rhs h
  write := write hooks receiver

def Written (hooks : Hooks S) (receiver : Value) (h : Heap S) (raw : Raw) (v : Value) :
    Outcome S Unit → Prop :=
  Flow (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    Flow (Compound.Property.key hooks t raw.2) fun prop u out =>
      ∃ result, Set hooks.calls u obj prop v receiver u.nodes.length result ∧
        setResult true result = out

variable {hooks : Hooks S} {index rhs : Expression S} {home : ObjectId} {receiver : Value}
  {h t u w : Heap S} {o : Object} {k v e : Value} {raw : Raw}

theorem write_iff {out : Outcome S Unit} :
    write hooks receiver h raw v = some out ↔ Written hooks receiver h raw v out := by
  apply chain_iff
  intro obj t result
  apply chain_iff
  intro prop u status
  constructor
  · intro ok
    obtain ⟨r,done,computed⟩ := Assign.map_some ok
    exact ⟨r,set_iff.mpr done,computed⟩
  · rintro ⟨r,done,rfl⟩
    rw [set_iff.mp done]; rfl

theorem resolved :
    resolve home index h = some (.normal raw,t) ↔
    ∃ key o, index h = some (.normal key,t) ∧ t.node home = some o ∧
      raw = (Prototypes.encode o.prototype,key) := by
  unfold resolve chain
  constructor
  · intro ok
    cases hit : index h with
    | none => rw [hit] at ok; cases ok
    | some pair =>
      obtain ⟨status,t⟩ := pair
      rw [hit] at ok
      cases status with
      | normal key =>
        cases node : t.node home with
        | none =>
          change (t.node home).bind _ = _ at ok
          rw [node] at ok; cases ok
        | some obj =>
          change (t.node home).bind _ = _ at ok
          rw [node] at ok; cases ok
          exact ⟨key,obj,rfl,node,rfl⟩
      | _ => cases ok
  · rintro ⟨_,_,first,second,rfl⟩
    rw [first]
    change (t.node home).bind _ = _
    rw [second]; rfl

theorem success :
    Executes (actions hooks home receiver index rhs) h (.normal v,w) ↔
    ∃ key t o u, index h = some (.normal key,t) ∧ t.node home = some o ∧
      rhs t = some (.normal v,u) ∧ Written hooks receiver u
        (Prototypes.encode o.prototype,key) v (.normal (),w) := by
  rw [normal_iff]
  constructor
  · rintro ⟨ref,x,y,lhs,right,set⟩
    obtain ⟨name,obj,idx,node,rfl⟩ := resolved.mp lhs
    exact ⟨_,_,_,_,idx,node,right,write_iff.mp set⟩
  · rintro ⟨name,_,obj,_,idx,node,right,set⟩
    exact ⟨_,_,_,resolved.mpr ⟨name,obj,idx,node,rfl⟩,right,write_iff.mpr set⟩

theorem index_throw (error : index h = some (.throwValue e,t)) :
    run (actions hooks home receiver index rhs) h = some (.throwValue e,t) := by
  apply run_iff.mpr
  apply Flow.thrown
  change resolve home index h = _
  rw [resolve,error];rfl

theorem rhs_throw (got : index h = some (.normal k,t)) (node : t.node home = some o)
    (error : rhs t = some (.throwValue e,u)) :
    run (actions hooks home receiver index rhs) h = some (.throwValue e,u) :=
  rhs_first (resolved.mpr ⟨k,o,got,node,rfl⟩) error

theorem null_after_rhs (got : index h = some (.normal k,t)) (node : t.node home = some o)
    (no : o.prototype = none) (right : rhs t = some (.normal v,u)) :
    run (actions hooks home receiver index rhs) h = some (.typeError,u) := by
  refine write_failed (resolved.mpr ⟨k,o,got,node,rfl⟩) right ?_
  apply write_iff.mpr
  rw [no]
  exact .failed rfl

end Super

end JsProof.Objects.Assignment
