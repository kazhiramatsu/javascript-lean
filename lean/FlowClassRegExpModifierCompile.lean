import FlowClassRegExpContextRun
import FlowClassRegExpThrow
import Test262RegExpModifier

/-! Recover the executable compilation from Decoded. ASCII is derived
    from the admitted pattern and flag grammar. No additional alphabet
    condition is assumed about the previous relational witness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

theorem rebuild (xs : Chars) : (xs.map Char.toNat).map Char.ofNat = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,ih,Char.ofNat_toNat]

theorem extract (xs : Chars) (ok : xs.all (fun c => c.toNat < 128) = true) :
    ascii (xs.map Char.toNat) = some xs := by
  rw [ascii]
  dsimp only
  rw [rebuild,ite_eq_left ⟨rfl,ok⟩]

theorem in_alphabet {xs : Chars} {c : Char}
    (small : xs.all (fun d => d.toNat < 128) = true)
    (hit : @List.contains Char ⟨fun a b => decide (a.toNat = b.toNat)⟩ xs c = true) :
    c.toNat < 128 := by
  induction xs with
  | nil => cases hit
  | cons d xs ih =>
    rw [List.contains_cons,Bool.or_eq_true] at hit
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    cases hit with
    | inl eq =>
      have same : c.toNat = d.toNat := of_decide_eq_true eq
      rw [same]
      exact small.1
    | inr tail => exact ih small.2 tail

theorem flags_ascii {xs : Chars}
    (valid : RegExpContext.Syntax.flags (bytes "giysm") xs = true) :
    xs.all (fun c => c.toNat < 128) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [RegExpContext.Syntax.flags,Bool.and_eq_true,Bool.and_eq_true] at valid
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨in_alphabet rfl valid.1.1,ih valid.2⟩

theorem pattern_ascii {xs : Chars}
    (ok : xs.all (fun c => 32 ≤ c.toNat && c.toNat < 127) = true) :
    xs.all (fun c => c.toNat < 128) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_lt (of_decide_eq_true ok.1.2),ih ok.2⟩

theorem compile_iff {x p} : compile x = some p ↔ Decoded x p := by
  refine ⟨decoded,?_⟩
  rintro ⟨⟨cs,fs,chars,opts,ok,read,modes,global,sticky⟩,numbered,flags⟩
  have admitted := ok
  rw [admits,Bool.and_eq_true,Bool.and_eq_true] at admitted
  rw [compile,← chars,← opts,extract _ (pattern_ascii admitted.1.2),
    extract _ (flags_ascii admitted.1.1)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left ok,read]
  change RegExpContext.build p.rule.body p.rule.count fs = some p
  rw [RegExpContext.build,ite_eq_left numbered,← modes,← global,← sticky,opts,← flags]

end JsProof.Test262.RegExpModifier.ModifierFlow
