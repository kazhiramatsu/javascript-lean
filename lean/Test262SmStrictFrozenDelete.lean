import Test262SmStrictFrozenKey

/-!
Execute a compressed witness of the ordinary string-hint branch, then prove correspondence with the shared delete operator. The throw decision happens after conversion, so both outcomes keep the effects of the one and only callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFrozen
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open SmStrictWrites (Store calls arithmetic)
open Objects.Compound
open JsProof.Test262.Compound.ArithmeticNumber (sum)

def operand (i : Nat) : Deletion.Evaluation Unit Unit :=
  Deletion.computed (SmStrictWrites.pureExpr (.object i))
    (fun h => Objects.get calls h g (key "p") (.object g) h.nodes.length)

def deny (strict : Bool) : Objects.Completion Bool :=
  if strict then .typeError else .normal false

def denied (strict : Bool) : Objects.Completion V :=
  if strict then .typeError else .normal (flag false)

structure Deleted (outer : Bool) (s : Text) (q : Query) (before t : Store) : Prop where
  update : Effects outer (enter before q) t
  entered : s = ascii "noconfig"
  retained : t.node before.nodes.length = some (frozen q)

theorem Deleted.executed {outer s q before t} (ok : Deleted outer s q before t) :
    Deletion.Deletes (hooks outer s) q.strict (operand before.nodes.length)
      (enter before q) (deny q.strict,t) := by
  have raw := fetched ok.update.subject
  have converted := (ok.update.once s).2.2
  apply Deletion.run_iff.mp
  unfold operand
  rw [Deletion.member_success (base:=.object before.nodes.length) (t:=enter before q) rfl raw]
  apply Deletion.member_iff.mpr
  refine Flow.normal (x:=before.nodes.length) (t:=enter before q) rfl ?_
  refine Flow.normal converted ?_
  rw [ok.entered]
  refine ⟨(.normal false,t),?_,?_⟩
  · exact .locked ok.retained (created before q).2.2.2.1 rfl
  · rfl

theorem Deleted.runs {outer s q before t} (ok : Deleted outer s q before t) :
    (Deletion.run (hooks outer s) q.strict (operand before.nodes.length) (enter before q)).map
      (Outcome.map flag) = some (denied q.strict,t) := by
  rw [Deletion.run_iff.mpr ok.executed]
  cases q.strict <;> rfl

-- The decision procedure reconstructs the only admitted coercion and
-- blocked deletion path. The resulting heap must keep the frozen object.
def execute (outer : Bool) (s : Text) (before : Store) (q : Query) : Option (Outcome Unit V) := do
  guard (decide (s = ascii "noconfig"))
  let h := enter before q
  guard (decide (lookup h g (key "p") = some (.object pId)))
  guard (decide (lookup h pId (.symbol sym) = some .undef))
  guard (decide (lookup h pId Conversion.toStringKey = some (.object f)))
  let (.normal _,t) ← Objects.Update.run (action outer) post h | none
  guard (decide (t.node before.nodes.length = some (frozen q)))
  pure (denied q.strict,t)

theorem deletion {outer s h q c t} (ok : execute outer s h q = some (c,t)) :
    c = denied q.strict ∧ Deleted outer s q h t := by
  obtain ⟨_,name,ok⟩ := unpack ok
  obtain ⟨_,p,ok⟩ := unpack ok
  obtain ⟨_,missing,ok⟩ := unpack ok
  obtain ⟨_,first,ok⟩ := unpack ok
  obtain ⟨⟨v,u⟩,inc,ok⟩ := unpack ok
  cases v with
  | normal value =>
    obtain ⟨_,retain,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,⟨⟨of_decide_eq_true (guarded p),of_decide_eq_true (guarded missing),
      of_decide_eq_true (guarded first),value,Objects.Update.run_iff.mp inc⟩,
      of_decide_eq_true (guarded name),of_decide_eq_true (guarded retain)⟩⟩
  | _ => cases ok

end JsProof.Test262.SmStrictFrozen
