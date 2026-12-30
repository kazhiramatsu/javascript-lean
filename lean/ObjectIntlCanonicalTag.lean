import ObjectIntlLanguage
import ObjectIntlLocaleList
import ObjectIntlOptions

/-!
ECMA-402 §§6.2.1–2 and UTS #35 Annex C. The language and
territory tables select a no-replacement fragment of CLDR 49.
Reject tags needing an unknown alias or an unsupported transformation.
Single ordered extensions are followed by opaque private-use material.
A u or t *inside* private use is never an extension boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
open Language (language region field part parts)
open Options (ascii)

def languages := ["ab","af","de","en","ff","fr","pt","th","zu"].map ascii
def territories := ["br","ca","cd","rt","th","us"].map ascii

def admitted (name : Text) (xs : List Text) := xs.any (fun k => decide (name = k))

theorem admits {name : Text} {xs} (yes : admitted name xs = true) : name ∈ xs := by
  induction xs with
  | nil => cases yes
  | cons k ks ih =>
    change (decide (name = k) || admitted name ks) = true at yes
    rw [Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases yes with rfl|ok
    · exact .head _
    · exact .tail _ (ih ok)

def privateTail : List Text → Bool
  | [] => true
  | [120]::xs => !xs.isEmpty && xs.all part
  | _ => false

/-- A lone attribute or one stable key/type, with no coalescing. -/
def unicode : List Text → Bool
  | [117]::[98,97,122]::rest => privateTail rest
  | [117]::[110,117]::[116,104,97,105]::rest => privateTail rest
  | rest => privateTail rest

def extensions : List Text → Bool
  | [97]::v::rest => field v && unicode rest
  | rest => unicode rest

def upper (c : Nat) := if 97 ≤ c ∧ c ≤ 122 then c-32 else c
def rest : List Text → List Text
  | [] => []
  | w::ws => if region w then ws else w::ws
def regularize : List Text → List Text
  | [] => []
  | w::ws => if region w then (w.map upper)::ws else w::ws

def stable : List Text → Bool
  | [] => true
  | w::ws => if region w then admitted w territories && extensions ws else extensions (w::ws)

def suffix : List Text → Text
  | [] => []
  | w::ws => 45 :: (w ++ suffix ws)

def normalized (s : Text) : Text :=
  (parts s).1 ++ suffix (regularize (parts s).2)

def valid (s : Text) :=
  Strings.allowed s && language (parts s).1 &&
    admitted (parts s).1 languages && stable (parts s).2 && !Language.rejected s

def canonical (s : Text) : Option Text :=
  if valid s then some (normalized s) else none

theorem scanned {phase words} (ok : Language.scan phase words = true) :
    Language.Tail phase words := by
  induction words generalizing phase with
  | nil => exact .done ok
  | cons w ws ih =>
    rw [Language.scan.eq_def] at ok
    dsimp only at ok
    split at ok
    · next one =>
      rw [Bool.and_eq_true] at ok
      by_cases priv : w = [120]
      · subst w
        rw [ite_eq_left rfl,Bool.and_eq_true,Bool.not_eq_true'] at ok
        exact .priv ok.1 ok.2.1 ok.2.2
      · rw [ite_eq_right priv,Bool.and_eq_true] at ok
        exact .ext ok.1 one priv ok.2.1 (ih ok.2.2)
    · next many =>
      have different := Bool.eq_false_iff.mpr many
      cases phase with
      | base vs =>
        change (Language.variant w && Language.fresh w vs &&
          Language.scan (.base (w::vs)) ws) = true at ok
        rw [Bool.and_eq_true,Bool.and_eq_true] at ok
        exact .base different ok.1.1 ok.1.2 (ih ok.2)
      | extension ks empty =>
        change (field w && Language.scan (.extension ks false) ws) = true at ok
        rw [Bool.and_eq_true] at ok
        exact .body different ok.1 (ih ok.2)

theorem envelope {s} (good : Language.rejected s = false) : Language.Necessary s := by
  change (!(language (parts s).1 && Language.scan (.base [])
    (Language.skip region (Language.skip Language.script (parts s).2)))) = false at good
  rw [Bool.not_eq_false',Bool.and_eq_true] at good
  exact ⟨good.1,scanned good.2⟩

structure Admitted (s result : Text) : Prop where
  input : Strings.allowed s = true
  primary : language (parts s).1 = true
  simple : (parts s).1 ∈ languages
  noAlias : stable (parts s).2 = true
  tail : extensions (rest (parts s).2) = true
  enclosed : Language.Necessary s
  spelling : result = normalized s

theorem simpleTail {ws} (ok : stable ws = true) : extensions (rest ws) = true := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    rw [stable] at ok
    rw [rest]
    split
    · next h =>
      rw [ite_eq_left h,Bool.and_eq_true] at ok
      exact ok.2
    · next h =>
      rw [ite_eq_right h] at ok
      exact ok

theorem accepted {s result} (ok : canonical s = some result) : Admitted s result := by
  rw [canonical] at ok
  split at ok
  · next h =>
    cases ok
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true'] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,admits h.1.1.2,h.1.2,simpleTail h.1.2,envelope h.2,rfl⟩
  · cases ok


end JsProof.Objects.Intl.Canonical
