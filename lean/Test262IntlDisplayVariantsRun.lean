import ObjectIntlDisplayVariantsRows
import ObjectIntlDisplayVariantsElement
import Test262IntlDisplayVariantsRead
import Test262IntlDisplayCodeRun

/-!
The exact loop sizes come from the parsed arrays. The certificate evaluates the independent input columns, then derives every accumulated code and every successful DisplayNames.of call using generic theorems.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayVariants
open Values Objects


open Intl.DisplayVariants
open IntlDisplayCode (Query)
open Intl.DisplayCode (wellFormed_iff)
open Intl.Options (ascii)

def query (r : Row) : Query := ⟨r.code,true,message r⟩
def invocation (p : Program) : IntlDisplayCode.Program := ⟨.language,(rows p).map query⟩

def size (p : Program) :=
  decide (p.languages.length = 3 ∧ p.scripts.length = 2 ∧ p.regions.length = 3 ∧ p.entries.length = 10)

def labels (p : Program) := p.languages ++ p.scripts ++ p.regions ++ p.entries
def labeled (e : Entry) := decide (e.word.isEmpty = e.label.isEmpty) &&
  decide (e.label.length ≤ 128) && Strings.allowed e.label
def verify (p : Program) := IntlDisplay.available .display && size p && fields p &&
  (labels p).all labeled && decide (calls p = 1476)

structure Walk (xs : Table) : Prop where
  order : ForIn.Walk ForIn.still (cells xs.length) (ForIn.start 0)
    ((number 0 xs).map fun x => key x.2) (cells xs.length)
  reads : ∀ z ∈ number 0 xs, ∀ call, Reads xs z call
  different : ∀ v ∈ number 0 xs, ∀ w ∈ number 0 xs,
    wanted v w = true ↔ w.1.word ≠ [] ∧ key w.2 ≠ key v.2

theorem walk {xs : Table} (fit : xs.length ≤ 10) (order : Order xs.length) : Walk xs := by
  exact ⟨by rw [numbered];exact order,fun _ mem => reads fit mem,fun _ a _ b => wanted_iff fit a b⟩

theorem accepted {p} (ok : Prepared p)
    (size : calls p = 1476) (available : IntlDisplay.available .display = true) :
    IntlDisplayCode.Passed (invocation p) := by
  apply IntlDisplayCode.verified
  rw [IntlDisplayCode.verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,Values.checked_all]
  refine ⟨⟨available,?_⟩,?_⟩
  · intro none
    have nil := List.isEmpty_iff.mp none
    have z := congrArg List.length nil
    change ((rows p).map query).length = 0 at z
    rw [List.length_map,counted,size] at z
    cases z
  · intro q mem
    obtain ⟨r,hit,rfl⟩ := mapped mem
    obtain ⟨bounded,valid⟩ := ok.accepted hit
    rw [IntlDisplayCode.checked,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨bounded,wellFormed_iff.mpr valid⟩

structure Passed (p : Program) : Prop where
  first : Walk p.languages
  second : Walk p.scripts
  third : Walk p.regions
  fourth : Walk p.entries
  checked : Prepared p
  labelsMatch : ∀ e ∈ labels p, e.word.isEmpty = e.label.isEmpty ∧ e.label.length ≤ 128 ∧
    Strings.allowed e.label = true
  start : ∀ l ∈ p.languages, ∀ (s r : Entry) (v : Cell),
    join [45] (compact [l.word,s.word,r.word,v.1.word]) = Row.code ⟨l,s,r,initial v⟩
  update : ∀ l s r v vs,
    Row.code ⟨l,s,r,vs ++ [v]⟩ = Row.code ⟨l,s,r,vs⟩ ++ 45::v.word
  count : (invocation p).items.length = 1476
  visits : IntlDisplayCode.Passed (invocation p)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,size,decide_eq_true_eq,
    decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d⟩ := ok.1.1.1.2
  have prepared := inspected ok.1.1.2
  refine ⟨walk (by rw [a];decide) (by rw [a];exact three),
    walk (by rw [b];decide) (by rw [b];exact two),
    walk (by rw [c];decide) (by rw [c];exact three),
    walk (by rw [d];decide) (by rw [d];exact ten),prepared,?_,?_,advanced,?_,
    accepted prepared ok.2 ok.1.1.1.1⟩
  · intro e mem
    have known := (Values.checked_all _ _).mp ok.1.2 _ mem
    rw [labeled,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at known
    exact ⟨known.1.1,known.1.2,known.2⟩
  · intro l mem s r v
    apply begins
    intro nil
    have yes := prepared.language l mem
    rw [primary,nil] at yes
    cases yes
  · change ((rows p).map query).length = 1476
    rw [List.length_map,counted,ok.2]

end JsProof.Test262.IntlDisplayVariants
