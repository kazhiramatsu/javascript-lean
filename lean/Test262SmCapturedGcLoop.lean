import Test262SmCapturedGcFlow

/-!
Exhaustion at the loop bound is proved by induction, with neither a step budget nor sampling. Arithmetic counters in the accepted Script are exact binary64 integers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCapturedGc
open Objects
open Values (Number)
open GeneratorMeta (V num Store objectProto)
open GeneratorControl (Flow)

-- j is the consumer's postfix counter. The value in the just-created
-- iterator result must equal its old value, and completion checks done.
inductive Drain : Nat → State → Nat → Memory → Prop where
  | done : Next s i ⟨.closed,h⟩ →
      IteratorResult.Created s.store.heap objectProto .undef true i h.heap →
      Drain 0 s j h
  | more : Next s i t →
      IteratorResult.Created s.store.heap objectProto (num j) false i t.store.heap →
      Drain n t (j+1) h → Drain (n+1) s j h

theorem Drain.unique {n s j h t} (p : Drain n s j h) (q : Drain n s j t) : h = t := by
  induction p generalizing t with
  | done r _ =>
    cases q with
    | done v _ =>
      have e := (Prod.mk.inj (GeneratorPause.Observed.unique r v)).2
      cases e; rfl
  | more r _ _ ih =>
    cases q with
    | more v _ tail =>
      have e := (Prod.mk.inj (GeneratorPause.Observed.unique r v)).2
      cases e; exact ih tail

theorem collected (n : Nat) (h : Memory) :
    ∃ out, Drain n (ready n h) h.x out ∧ out.x = h.x+n ∧
      out.cell = h.cell ∧ out.foo = h.foo := by
  induction n generalizing h with
  | zero => exact ⟨finish h,.done (last _) (exhausted_result _),rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨out,rest,total,key,bound⟩ := ih (after n h).store
    have trace : Drain n (after n h) (h.x+1) out := by
      cases rest with
      | done run fresh => exact .done run fresh
      | more run fresh tail => exact .more run fresh tail
    refine ⟨out,.more (advance n h) (old_result n h) trace,?_,key,bound⟩
    change out.x = (h.x+1)+n at total
    rw [total,Nat.add_right_comm,Nat.add_assoc]

theorem drain (n : Nat) (h : Memory) :
    ∃ out, Drain n (begin n h) h.x out ∧
      out.x = h.x+n ∧ out.cell = h.cell ∧ out.foo = some h.cell := by
  obtain ⟨out,steps,final,key,published⟩ := collected n (publish h)
  refine ⟨out,?_,final,key,published⟩
  cases steps with
  | done run fresh => exact .done ((captures _ _ _ _).mpr run) fresh
  | more run fresh tail => exact .more ((captures _ _ _ _).mpr run) fresh tail

theorem completed {n : Nat} {h out : Memory} (ok : Drain n (begin n h) h.x out) :
    out.x = h.x+n ∧ out.cell = h.cell ∧ out.foo = some h.cell := by
  obtain ⟨u,p,good⟩ := drain n h
  cases ok.unique p
  exact good

theorem exact_index {i n : Nat} (below : i ≤ n) (limit : n ≤ 2^53) :
    (Number.ofNat i).finiteUnits = some (false,i*2^1074) :=
  Number.natural_exact (Nat.le_trans below limit)

end JsProof.Test262.SmCapturedGc
