import ObjectIntlListResult

/-!
The custom iterator visits every cell once in order, then terminates
without a further write. The count is exact. The generic run is
paired with an ordered derivation for the source-level reads, numeric
increment and assignment on each transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList.User
open ArrayJoin (item)
open Iteration (Moved)
open Values (Text)
variable {xs seen : Items} {i : Nat} {h t : Memory} {inc : Nat → Prop}

inductive Walk (inc : Nat → Prop) (xs : Items) : Nat → Memory → Items → Memory → Prop where
  | done {h t : Memory} (test : Guard xs xs.length h true)
      (stop : Moved (hooks xs) true record h (.exhausted,t)) : Walk inc xs xs.length h [] t
  | more {i : Nat} {h : Memory} {x : Text} {u t : Memory} {rest : Items} (test : Guard xs i h false) (body : Access inc i h x)
      (yielded : Moved (hooks xs) true record h (.item (text x),u))
      (tail : Walk inc xs (i+1) u rest t) : Walk inc xs i h (x::rest) t

theorem Walk.scanned {rest} (path : Walk inc xs i h rest t) (seen : Items) :
    Scanned (hooks xs) record seen h (rest.length+1) (.normal (seen ++ rest),t) := by
  induction path generalizing seen with
  | done _ stop => rw [List.append_nil]; exact .done stop
  | @more i h x u t rest _ _ yielded _ ih =>
    have next := ih (seen ++ [x])
    rw [List.append_assoc] at next
    exact .string yielded next

theorem suffix (step : ∀ k, k < 8 → inc k) (rest : Items) (c : Cursor xs i h)
    (length : xs.length = i + rest.length) (slots : ∀ j, item xs (i+j) = item rest j) :
    ∃ t, Walk inc xs i h rest t ∧ Cursor xs xs.length t := by
  induction rest generalizing h i with
  | nil =>
    change xs.length = i at length
    subst i
    have guard := c.test (Nat.le_refl _)
    rw [decide_eq_true (Nat.le_refl _)] at guard
    exact ⟨_,.done guard (c.halted (slots 0)),c.endStep⟩
  | cons x rest ih =>
    have live : i < xs.length := by
      rw [length,List.length_cons,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right ..)
    have guard := c.test (Nat.le_of_lt live)
    rw [decide_eq_false (Nat.not_le_of_gt live)] at guard
    have hit : item xs i = some x := slots 0
    have len : xs.length = i+1+rest.length := by
      rw [Nat.add_assoc,Nat.add_comm 1];exact length
    have cells : ∀ j, item xs (i+1+j) = item rest j := by
      intro j; rw [Nat.add_assoc,Nat.add_comm 1];exact slots (j+1)
    obtain ⟨t,path,last⟩ := ih (c.advance x) len cells
    exact ⟨t,.more guard (c.postfixRead hit (step i (Nat.lt_of_lt_of_le live c.small)))
      (c.yielded hit) path,last⟩

structure Full (inc : Nat → Prop) (sym : SymbolId) (xs : Items) (t : Memory) : Prop where
  started : ∀ invoke, Set invoke (before sym xs) 6 countKey (number 0) (.object 6) 3
    (.normal true,counted sym xs) ∧ Set invoke (counted sym xs) 6 sourceKey (.object 5)
      (.object 6) 3 (.normal true,initial sym xs)
  path : Walk inc xs 0 (initial sym xs) xs t
  finished : Cursor xs xs.length t
  common : Extracted (hooks xs) sym (initial sym xs) (.object 6) (xs.length+1) (.normal xs,t)
  execution : run (hooks xs) sym (xs.length+1) (.object 6) (initial sym xs) = some (.normal xs,t)

theorem completeRun (sym : SymbolId) (step : ∀ k, k < 8 → inc k) (small : xs.length ≤ 8) :
    ∃ t, Full inc sym xs t := by
  have slots : ∀ i, item xs (0+i) = item xs i := fun i => by rw [Nat.zero_add]
  obtain ⟨t,path,last⟩ := suffix step xs (start sym xs small) (Nat.zero_add _).symm slots
  have common : Extracted (hooks xs) sym (initial sym xs) (.object 6) (xs.length+1) (.normal xs,t) :=
    .ready (acquired sym xs) (path.scanned [])
  exact ⟨t,constructor _ _,path,last,common,common.run (Nat.le_refl _)⟩

end JsProof.Objects.Intl.StringList.User
