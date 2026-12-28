import Test262KeyedRequestExpressions

/-!
Each assertion uses the post-state of its previous operand. Abrupt
completion is checked against the requested built-in class. An error
constructed by the callback must retain its allocated identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)


def caught (s : State) (fault : Fault) : Reply → Bool
  | .typeError => match fault with | .typeError => true | _ => false
  | .throwValue (.object i) => match fault with
    | .error => decide (s.raised = some i)
    | _ => false
  | _ => false

def Caught (s : State) (fault : Fault) (r : Reply) : Prop :=
  match fault with
  | .typeError => r = .typeError
  | .error => ∃ id, r = .throwValue (.object id) ∧ s.raised = some id

def run (s : State) : Cmd → Option State
  | .bind b x e => do
    let (v,t) ← normal s e
    declare t b x v
  | .define x b =>
    let (v,t) := allocate s b
    declare t .mutableVar x v
  | .effect e => do return (← normal s e).2
  | .same left right => do
    let (v,t) ← normal s left
    let (w,z) ← normal t right
    guard (decide (v = w))
    return z
  | .throws k e => do
    let (r,t) ← eval s e
    guard (caught t k r)
    return t

def Step (s z : State) : Cmd → Prop
  | .bind b x e => ∃ v t, Evaluated s e (.normal v) t ∧ declare t b x v = some z
  | .define x b =>
    declare (allocate s b).2 .mutableVar x (allocate s b).1 = some z
  | .effect e => ∃ v, Evaluated s e (.normal v) z
  | .same left right => ∃ v t, Evaluated s left (.normal v) t ∧ Evaluated t right (.normal v) z
  | .throws k e => ∃ r, Evaluated s e r z ∧ Caught z k r

variable {s z : State} {k : Fault} {r : Reply} {cmd : Cmd}

theorem caught_sound (ok : caught s k r = true) : Caught s k r := by
  cases k <;> cases r <;> try cases ok
  · rename_i v
    cases v <;> try cases ok
    exact ⟨_,rfl,of_decide_eq_true ok⟩
  · exact rfl
  · rename_i v
    cases v <;> cases ok

theorem caught_complete (ok : Caught s k r) : caught s k r = true := by
  cases k with
  | typeError => cases ok;rfl
  | error =>
    obtain ⟨_,rfl,raised⟩ := ok
    exact decide_eq_true raised

theorem step_iff : run s cmd = some z ↔ Step s z cmd := by
  cases cmd <;> constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    exact ⟨_,_,normal_iff.mp ran,done⟩
  · rintro ⟨_,_,ran,done⟩
    exact repack (normal_iff.mpr ran) done
  · exact fun ok => ok
  · exact fun ok => ok
  · intro ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    cases done
    exact ⟨_,normal_iff.mp ran⟩
  · rintro ⟨_,ran⟩
    exact repack (normal_iff.mpr ran) rfl
  · intro ok
    obtain ⟨⟨_,_⟩,l,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,r,more⟩ := unpack more
    obtain ⟨_,eq,done⟩ := unpack more
    cases of_decide_eq_true (guarded eq)
    cases done
    exact ⟨_,_,normal_iff.mp l,normal_iff.mp r⟩
  · rintro ⟨v,_,l,r⟩
    refine repack (normal_iff.mpr l) (repack (normal_iff.mpr r) ?_)
    dsimp only
    rw [decide_eq_true (Eq.refl v)];rfl
  · intro ok
    obtain ⟨⟨_,_⟩,ran,more⟩ := unpack ok
    obtain ⟨_,expected,done⟩ := unpack more
    cases done
    exact ⟨_,eval_iff.mp ran,caught_sound (guarded expected)⟩
  · rintro ⟨r,ran,expected⟩
    refine repack (eval_iff.mpr ran) ?_
    dsimp only
    rw [caught_complete expected];rfl
end JsProof.Test262.KeyedRequest
