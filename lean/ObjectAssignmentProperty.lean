import ObjectAssignment
import ObjectCompoundProperty

/-!
Ordinary member assignment, §§6.2.5.6 and 13.3.3–4. Index evaluation
produces a raw name. Key conversion occurs on the post-RHS heap. The
original receiver is supplied to Set.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Assignment
open Values

namespace Property
open Compound (Flow chain chain_iff setResult)
open Compound.Property (Hooks Expression Raw resolve resolve_iff)
variable {S : Type}

def write (hooks : Hooks S) (strict : Bool) (h : Heap S) (raw : Raw) (v : Value) :
    Option (Outcome S Unit) :=
  chain (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    chain (Compound.Property.key hooks t raw.2) fun key u =>
      (Objects.set hooks.calls u obj key v raw.1 u.nodes.length).map (setResult strict)

def actions (hooks : Hooks S) (strict : Bool) (base index rhs : Expression S) :
    Actions S Raw where
  resolve := resolve base index
  rhs h _ := rhs h
  write := write hooks strict

def Written (hooks : Hooks S) (strict : Bool) (h : Heap S) (raw : Raw) (v : Value) :
    Outcome S Unit → Prop :=
  Flow (Lineage.coerce hooks.realm h raw.1) fun obj t =>
    Flow (Compound.Property.key hooks t raw.2) fun key u out =>
      ∃ result, Set hooks.calls u obj key v raw.1 u.nodes.length result ∧
        setResult strict result = out

variable {hooks : Hooks S} {strict : Bool} {base index rhs : Expression S}
  {h t u w z : Heap S} {b k v e : Value} {raw : Raw}

theorem write_iff {out : Outcome S Unit} :
    write hooks strict h raw v = some out ↔ Written hooks strict h raw v out := by
  apply chain_iff
  intro obj t result
  apply chain_iff
  intro key u status
  constructor
  · intro ok
    obtain ⟨r,done,computed⟩ := Assign.map_some ok
    exact ⟨r,set_iff.mpr done,computed⟩
  · rintro ⟨r,done,rfl⟩
    rw [set_iff.mp done]; rfl

theorem success :
    Executes (actions hooks strict base index rhs) h (.normal v,z) ↔
    ∃ b t k u w, base h = some (.normal b,t) ∧ index t = some (.normal k,u) ∧
      rhs u = some (.normal v,w) ∧ Written hooks strict w (b,k) v (.normal (),z) := by
  rw [normal_iff]
  constructor
  · rintro ⟨ref,x,y,lhs,right,set⟩
    cases resolve_iff.mp lhs with
    | normal first next =>
      cases next with
      | normal second result =>
        cases result
        exact ⟨_,_,_,_,_,first,second,right,write_iff.mp set⟩
  · rintro ⟨_,_,_,_,_,first,second,right,write⟩
    exact ⟨_,_,_,resolve_iff.mpr (.normal first (.normal second rfl)),right,write_iff.mpr write⟩

theorem index_throw (first : base h = some (.normal b,t))
    (second : index t = some (.throwValue e,u)) :
    run (actions hooks strict base index rhs) h = some (.throwValue e,u) :=
  run_iff.mpr (.thrown (resolve_iff.mpr (.normal first (.thrown second))))

theorem rhs_throw (first : base h = some (.normal b,t))
    (second : index t = some (.normal k,u)) (right : rhs u = some (.throwValue e,w)) :
    run (actions hooks strict base index rhs) h = some (.throwValue e,w) :=
  rhs_first (resolve_iff.mpr (.normal first (.normal second rfl))) right

theorem null_after_rhs (first : base h = some (.normal b,t))
    (second : index t = some (.normal k,u)) (right : rhs u = some (.normal v,w))
    (nullish : Lineage.Nullish b) :
    run (actions hooks strict base index rhs) h = some (.typeError,w) := by
  refine write_failed (resolve_iff.mpr (.normal first (.normal second rfl))) right ?_
  apply write_iff.mpr
  rcases nullish with rfl | rfl <;> exact .failed rfl

theorem key_throws_after_rhs {obj : ObjectId} {box : Heap S}
    (first : base h = some (.normal b,t)) (second : index t = some (.normal k,u))
    (right : rhs u = some (.normal v,w))
    (boxed : Lineage.coerce hooks.realm w b = some (.normal obj,box))
    (bad : Compound.Property.key hooks box k = some (.throwValue e,z)) :
    run (actions hooks strict base index rhs) h = some (.throwValue e,z) :=
  write_thrown (resolve_iff.mpr (.normal first (.normal second rfl))) right
    (write_iff.mpr (.normal boxed (.thrown bad)))

end Property

end JsProof.Objects.Assignment
