import JPreservationWitness

/-!
A projected representation invariant for the actual Has judgment.
Result records and result values can also be recovered by eliminating
a list, option or pair, so every such path is included.
-/
namespace JsProof.JSCert.Typed.Invariant.Shape
open Concrete Total Window
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

/-- Spine shape is additionally required for the sorts of lists used
    by statement sequences, labels, expressions and argument lists. -/
def spine : Ty → Bool
  | .t_stat | .t_element | .t_expr | .t_label | .t_value => true
  | _ => false

def needed : Ty → Bool
  | .t_res | .t_resvalue => true
  | .opt a => needed a
  | .seq a => spine a || needed a
  | .pair a b => needed a || needed b
  | _ => false

def Valid : Ty → T → Prop
  | .t_res, x => x.ok = true →
      ∃ k v l, x = T.node "res" [k,v,l] ∧ asVal v = v
  | .t_resvalue, x => x.ok = true → asVal x = x
  | .opt a, x => x ≠ absent → Valid a (x.atN 0)
  | .seq a, x => (∀ v ∈ x.args, Valid a v) ∧
      (needed (.seq a) = true → x.ok = true → x = ls x.args)
  | .pair a b, x => ∀ v w, x = pair v w → Valid a v ∧ Valid b w
  | _, _ => True

inductive AllValid : List Ty → List T → Prop where
  | nil : AllValid [] []
  | cons {a ts x xs} : Valid a x → AllValid ts xs → AllValid (a :: ts) (x :: xs)

theorem irrelevant (a : Ty) (x : T) (skip : needed a = false) : Valid a x := by
  induction a generalizing x with
  | opt _ ih => exact fun _ => ih _ skip
  | seq a ih =>
    change (spine a || needed a) = false at skip
    exact ⟨fun _ _ => ih _ (Bool.or_eq_false_iff.mp skip).2,
      fun yes => False.elim (Bool.noConfusion (skip.symm.trans yes))⟩
  | pair a b ih jh =>
    change (needed a || needed b) = false at skip
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp skip
    exact fun _ _ _ => ⟨ih _ left,jh _ right⟩
  | t_res | t_resvalue => cases skip
  | _ => exact True.intro

theorem fault (a : Ty) (tag : String) : Valid a (.fault tag) := by
  induction a generalizing tag with
  | opt _ ih => exact fun _ => ih "index"
  | seq => exact ⟨fun _ mem => False.elim (List.not_mem_nil mem),
      fun _ h => by simp [T.ok] at h⟩
  | pair => exact fun _ _ eq => by cases eq
  | t_res | t_resvalue => exact fun h => by simp [T.ok] at h
  | _ => exact True.intro

theorem construct {a : Ty} {k : String} {xs : List T}
    (prove : xs.all T.ok = true → Valid a (op {} k xs)) : Valid a (op {} k xs) := by
  cases h : xs.all T.ok with
  | true => exact prove h
  | false =>
    have fail : op {} k xs = .fault k := by simp [op,h]
    rw [fail]
    exact fault _ _

/-- The complete list of operations whose output is relevant. -/
inductive Produces : String → List Ty → Ty → Prop where
  | snoc {a} : Produces "&" [.seq a,a] (.seq a)
  | concat {a} : Produces "++" [.seq a,.seq a] (.seq a)
  | append {a} : Produces "LibList.append" [.seq a,.seq a] (.seq a)
  | make {a b} : Produces "," [a,b] (.pair a b)
  | none {a} : Produces "None" [] (.opt a)
  | some {a} : Produces "Some" [a] (.opt a)
  | nil {a} : Produces "nil" [] (.seq a)
  | fallback {a} : Produces "unsome_default" [a,.opt a] a
  | cons {a} : Produces "::" [a,.seq a] (.seq a)
  | stop : Produces "res_break" [.t_label] .t_res
  | skip : Produces "res_continue" [.t_label] .t_res
  | empty : Produces "res_empty" [] .t_res
  | record : Produces "res_intro" [.t_restype,.t_resvalue,.t_label] .t_res
  | normal : Produces "res_normal" [.t_resvalue] .t_res
  | overwrite : Produces "res_overwrite_value_if_empty" [.t_resvalue,.t_res] .t_res
  | returned : Produces "res_return" [.t_resvalue] .t_res
  | raised : Produces "res_throw" [.t_resvalue] .t_res
  | extract : Produces "res_value" [.t_res] .t_resvalue
  | missing : Produces "resvalue_empty" [] .t_resvalue
  | ref : Produces "resvalue_ref" [.t_ref] .t_resvalue
  | value : Produces "resvalue_value" [.t_value] .t_resvalue

end JsProof.JSCert.Typed.Invariant.Shape
