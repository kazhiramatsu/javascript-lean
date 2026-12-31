import ObjectIntlLocaleNumerals
import Test262IntlLocaleDirectionCases

/-!
A whole-script comparison of a preferred-list draft with the published
singleton algorithm. The assumptions give locale data, not assertions.
English and Saudi Arabic only constrain the in-use list. Arabic and Hindi
allow arbitrary other entries and any valid preference order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleNumerals
open Values Objects


open Intl.Options (ascii)
open Intl.LocaleNumerals
open IntlLocaleDirection (Observed)

inductive Locale where
  | en | ar | sa | hi
  deriving DecidableEq, Repr, Lean.ToExpr

def Locale.tag : Locale → Intl.LocaleDirection.Tag
  | .en => ⟨"en",none,none⟩
  | .ar => ⟨"ar",none,none⟩
  | .sa => ⟨"ar",none,some "SA"⟩
  | .hi => ⟨"hi",none,none⟩

def primary : Locale → Text
  | .sa => ascii "arab"
  | _ => ascii "latn"

def other : Locale → Option Text
  | .ar => some (ascii "arab")
  | .hi => some (ascii "deva")
  | _ => none

def study := [Locale.en,.ar,.sa,.hi]

structure LocaleData (d : Catalog) (loc : Locale) : Prop extends Admissible d where
  common : d.first = primary loc
  sole : other loc = none → d.used = [d.first]
  additional : ∀ x, other loc = some x → x ∈ d.used ∧ x ∈ d.supported

def exampleEntry (l : Locale) : Catalog :=
  let xs := (other l).toList
  ⟨primary l,xs,primary l :: xs⟩

theorem singleton {α : Type} (a : α) : [a].Nodup :=
  .cons (fun _ h => by cases h) .nil

theorem pair {α : Type} {a b : α} (neq : a ≠ b) : [a,b].Nodup :=
  .cons (fun x h => by
    rw [List.mem_singleton] at h
    rw [h]
    exact neq) (singleton b)

theorem attainable (l : Locale) : LocaleData (exampleEntry l) l := by
  cases l <;> refine ⟨⟨?_,rfl,?_⟩,rfl,?_,?_⟩
  all_goals first | exact singleton _ | exact pair (by decide) | (intro h; cases h <;> rfl) |
    (intro x h; cases h <;> exact ⟨.tail _ (.head _),.tail _ (.head _)⟩) | decide

def questions (l : Locale) (xs : List Text) : List Bool :=
  match other l with
  | none => [decide (xs = [primary l])]
  | some x => [decide (xs.head? = some (primary l)),(index x xs).isSome]

theorem distinct {l : Locale} {x} (h : other l = some x) : x ≠ primary l := by
  cases l <;> cases h <;> decide

theorem answers {l d} (ok : LocaleData d l) :
    questions l d.draft = (other l).elim [true] (fun _ => [true,true]) ∧
    questions l d.current = (other l).elim [true] (fun _ => [true,false]) := by
  rw [questions,questions]
  cases found : other l with
  | none =>
    have supported : has d.first d.supported = true := has_iff.mpr (.head _)
    have single : d.draft = [d.first] := by
      rw [Catalog.draft,ok.sole found,List.filter_cons,supported]; rfl
    rw [single,Catalog.current,ok.common,decide_eq_true (rfl : [primary l] = _)]
    exact ⟨rfl,rfl⟩
  | some x =>
    obtain ⟨present,supported⟩ := ok.additional x found
    obtain ⟨yes,no⟩ := difference present supported (fun eq => distinct found (eq.trans ok.common))
    have right := ok.top
    rw [ok.common] at right
    have old : d.current.head? = some (primary l) := (same_head ok.toAdmissible).symm.trans right
    dsimp only
    rw [yes,no,decide_eq_true right,decide_eq_true old]
    exact ⟨rfl,rfl⟩

def results (d : Locale → Catalog) (choose : Catalog → List Text) :=
  study.flatMap fun loc => questions loc (choose (d loc))

theorem comparison {d : Locale → Catalog} (ok : ∀ l, LocaleData (d l) l) :
    Observed (results d Catalog.draft) none ∧
    Observed (results d Catalog.current) (some 2) := by
  change Observed (questions .en _ ++ (questions .ar _ ++ (questions .sa _ ++
    (questions .hi _ ++ [])))) none ∧
    Observed (questions .en _ ++ (questions .ar _ ++ (questions .sa _ ++
    (questions .hi _ ++ [])))) (some 2)
  rw [(answers (ok .en)).1,(answers (ok .ar)).1,(answers (ok .sa)).1,(answers (ok .hi)).1,
      (answers (ok .en)).2,(answers (ok .ar)).2,(answers (ok .sa)).2,(answers (ok .hi)).2]
  exact ⟨.step (.step (.step (.step (.step (.step .done))))),.step (.step .stop)⟩

end JsProof.Test262.IntlLocaleNumerals
