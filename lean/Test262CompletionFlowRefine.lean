import Test262CompletionFlowRefineLoop

/-!
Increasing both independent budgets preserves every previously
successful evaluation, including all abrupt completions. This holds
for any nested syntax tree, even outside the source reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

variable {a b : Statement → Action} {x y : Action}

theorem protect_refine (larger : Refines x y) : Refines (protect x) (protect y) := by
  intro s c t ok
  rw [protect] at ok ⊢
  obtain ⟨⟨r,v⟩,hit,rest⟩ := unpack ok
  exact repack (larger _ _ _ hit) rest

theorem branch_refine {f g : Action} (larger : Refines x y) (other : Refines f g)
    (test : Condition) : Refines (selected test x f) (selected test y g) := by
  intro s c t ok
  rw [selected] at ok ⊢
  obtain ⟨⟨flag,v⟩,condition,rest⟩ := unpack ok
  refine repack condition ?_
  cases flag with
  | false => exact protect_refine other _ _ _ rest
  | true => exact protect_refine larger _ _ _ rest

theorem catch_refine (larger : Grows a b) (body : Statement) (handler : Option Statement) :
    Refines (handle (a body) (handler.map a)) (handle (b body) (handler.map b)) := by
  intro s c t ok
  rw [handle] at ok ⊢
  obtain ⟨⟨⟨kind,v⟩,u⟩,hit,rest⟩ := unpack ok
  refine repack (larger _ _ _ _ hit) ?_
  cases kind <;> cases handler <;> first | exact rest | skip
  cases v with
  | none => cases rest
  | some _ => exact larger _ _ _ _ rest

theorem final_refine (larger : Grows a b) (run : Refines x y) (tail : Option Statement) :
    Refines (finalize x (tail.map a)) (finalize y (tail.map b)) := by
  intro s c t ok
  cases tail with
  | none =>
    rw [finalize] at ok ⊢
    obtain ⟨⟨r,u⟩,hit,rest⟩ := unpack ok
    exact repack (run _ _ _ hit) rest
  | some stmt =>
    obtain ⟨r,u,q,body,hit,eq⟩ := finalize_iff.mp ok
    exact finalize_iff.mpr ⟨r,u,q,run _ _ _ body,larger stmt _ _ _ hit,eq⟩

theorem level_refine (nested : Grows a b) {n m} (budget : n ≤ m) :
    Grows (level n a) (level m b) := by
  intro stmt
  cases stmt with
  | blank | value | jump | raise => exact fun _ _ _ h => h
  | block items => exact sequence_refine nested items
  | choose test yes no => exact branch_refine (nested yes) (nested no) test
  | label name body =>
    intro s c t ok
    rw [level] at ok ⊢
    obtain ⟨⟨r,u⟩,hit,rest⟩ := unpack ok
    exact repack (nested _ _ _ _ hit) rest
  | once labels body => exact once_refine (nested body) labels
  | loop setup cond update body => exact counted_refine (nested body) setup cond update budget
  | each name feed body =>
    exact each_refine (nested body) name feed.closable feed.enumerate .undef
  | switchOn v cs => exact switch_refine nested v cs
  | attempt body handler final =>
    exact final_refine nested (catch_refine nested body handler) final
  | withEmpty body => exact protect_refine (nested body)

theorem evaluation_grows {n m r k : Nat} (depth : n ≤ m) (rounds : r ≤ k) :
    Grows (evaluate r n) (evaluate k m) := by
  induction n generalizing m with
  | zero => intro _ _ _ _ bad; cases bad
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ depth)
    | succ m => exact level_refine (ih (Nat.le_of_succ_le_succ depth)) rounds

theorem Script.grows (p : Script) {n m r k : Nat} (depth : n ≤ m) (rounds : r ≤ k) :
    Refines (p.run n r) (p.run m k) := by
  intro s c t ok
  obtain ⟨u,v,reserved,entered,body⟩ := script_iff.mp ok
  exact script_iff.mpr ⟨u,v,reserved,entered,evaluation_grows depth rounds _ _ _ _ body⟩

end JsProof.Test262.Completions.Flow
