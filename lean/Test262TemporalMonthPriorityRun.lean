import Test262TemporalMonthPriorityLoop

/-!
Thread one heap through individual calls and arbitrarily many forEach traversals. The initial realm witnesses all assumptions on method resolution and distinct error constructors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

inductive Instruction where
  | one (test : Form)
  | each (codes : List Text) (ops : List Action)
  deriving Lean.ToExpr

structure Program where
  family : Family
  statements : List Instruction
  deriving Lean.ToExpr

def accepts (f : Family) : Instruction → Bool
  | .one q => allowed f {} q
  | .each codes ops => checkLoop f codes ops

def check (p : Program) :=
  !p.statements.isEmpty && supported p.family && p.statements.all (accepts p.family)

inductive Steps (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family) :
    World S → List Instruction → World S → Prop where
  | done {w : World S} : Steps strict r e fn f w [] w
  | assertThrows {w u t q x rest : _} : Form.eval q {} = some x → Run strict r e fn f x w u →
      Steps strict r e fn f u rest t → Steps strict r e fn f w (.one q :: rest) t
  | forEach {w u t codes ops rest : _} : Loop strict r e fn f codes ops w u →
      Steps strict r e fn f u rest t → Steps strict r e fn f w (.each codes ops :: rest) t

def Verified (strict : Bool) (p : Program) :=
  p.statements.isEmpty = false ∧ supported p.family = true ∧
  ∀ {S : Type} {r e fn} {w : World S}, Context r e fn p.family w →
    ∃ t, Steps strict r e fn p.family w p.statements t ∧ w.extendsHeap t

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro S r e fn w c
  have all := ok.2
  generalize p.statements = js at all ⊢
  induction js generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases j with
    | one q =>
      have a := all.1
      rw [accepts] at a
      obtain ⟨x,u,h,call,wu⟩ := applied strict c a
      obtain ⟨t,more,ut⟩ := ih (c.more wu) all.2
      exact ⟨_,.assertThrows h call more,World.append wu ut⟩
    | each codes ops =>
      have a := all.1
      rw [accepts] at a
      obtain ⟨u,h,wu⟩ := loop strict c a
      obtain ⟨t,more,ut⟩ := ih (c.more wu) all.2
      exact ⟨_,.forEach h more,World.append wu ut⟩

theorem realized {p : Program} (v : Verified strict p) :
    ∃ t, Steps strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11
      p.family (initial p.family) p.statements t := by
  obtain ⟨t,h,_⟩ := v.2.2 (witness p.family)
  exact ⟨t,h⟩

end JsProof.Test262.TemporalMonthPriority
