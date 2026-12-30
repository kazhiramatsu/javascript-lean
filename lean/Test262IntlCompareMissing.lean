import Test262IntlCompareSetup
import Test262IntlLanguageTagsLoop

/-!
The omitted, undefined and literal argument calls are proven to deliver identical inputs. Exact SameValue of the Numeric return, as opposed to only its sign, is conditional on stable results across fresh default Collator instances.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompare
open Values Objects


open Intl.Compare (Comparator text undefined Same same run resolved)
open IntlLanguageTags (Indexed iterate)
open ArrayCallback.Dense (buffer start)

def allowed : Objects.Value → Bool
  | .primitive (.text s) => Strings.allowed s
  | _ => false

def Confirmed (v : Objects.Value) :=
  ∃ s, v = text s ∧ Strings.allowed s = true ∧
    ∀ (S : Type) (ops : Strings.Ops S) (h : Heap S),
    Same ops h s ∧ ∀ a b c d : Comparator,
      a s undefined = b s undefined → c s undefined = d s undefined →
      run ops h v [] (resolved a) = run ops h v [.undef] (resolved b) ∧
      run ops h v [.undef] (resolved c) = run ops h v [text undefined] (resolved d)

theorem confirmed {v : Objects.Value} (ok : allowed v = true) : Confirmed v := by
  cases v with
  | primitive x =>
    cases x with
    | text s =>
      refine ⟨s,rfl,ok,?_⟩
      intro S ops h
      have yes := same (s:=s) ok ops h
      refine ⟨yes,?_⟩
      intro a b c d xy zw
      constructor
      · change run ops h (text s) [] (resolved a) = run ops h (text s) [.undef] (resolved b)
        rw [(yes _ _).1,(yes _ _).2.1,resolved,resolved,xy]
      · change run ops h (text s) [.undef] (resolved c) = run ops h (text s) [text undefined] (resolved d)
        rw [(yes _ _).2.1,(yes _ _).2.2,resolved,resolved,zw]
    | _ => cases ok
  | _ => cases ok

def check (ss : List Text) :=
  !ss.isEmpty && decide (ss.length ≤ Arrays.maxLength) && (ss.map text).all allowed

def samples (ss : List Text) : Realm := ⟨[buffer none (ss.map text)],()⟩

def Visits (ss : List Text) := ss.isEmpty = false ∧
  ∀ call, Indexed call (samples ss) 0 ss.length Confirmed 0 (ss.map text)

theorem visits {ss} (ok : check ss = true) : Visits ss := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have len : (ss.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map];exact of_decide_eq_true ok.1.2
  refine ⟨ok.1.1,?_⟩
  intro call
  have used := iterate call (h:=samples ss) (a:=0) (p:=none) rfl len (start _) ok.2
    (fun _ t => confirmed t)
  rw [List.length_map] at used
  exact used

end JsProof.Test262.IntlCompare
