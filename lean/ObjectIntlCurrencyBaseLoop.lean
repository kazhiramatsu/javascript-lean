import ObjectIntlCurrencyBaseResult

/-!
Each dense input row has four invocations, in base/extended and currency/default order. Both locale requests are singleton arrays. No language data selection may supply a missing currency code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CurrencyBase
open Values (Text)
open Numeral (Catalog resolve)
open NumberUnit (Executed)
open Locales (text)

def useTag (full : Bool) (s : Text) := tag s full

structure Singleton (s : Text) (full : Bool) : Prop where
  input : ∀ p (h : Heap Unit), Canonical.Created p h [useTag full s]
  irrelevant : ∀ d : Catalog, system full = none ∧
    resolve d ⟨s,system full,none⟩ = ⟨s,d.defaultSystem⟩

theorem singletonRequest {s} (ok : Accepted s) (full : Bool) : Singleton s full :=
  ⟨fun _ _ => Canonical.created _ _ (show 1 ≤ Arrays.maxLength from by decide),fun d => ok.ignored d full⟩

structure CallsOn (s : Text) (full valid : Bool) (c : Cell) : Prop where
  locales : Singleton s full
  explicitStyle : Judge valid c true
  withoutStyle : Judge valid c false

structure Both (s : Text) (valid : Bool) (c : Cell) : Prop where
  base : CallsOn s false valid c
  extended : CallsOn s true valid c

inductive Loop (s : Text) (valid : Bool) : List Cell → Prop where
  | endOfRows : Loop s valid []
  | invoke : Both s valid c → Loop s valid cs → Loop s valid (c :: cs)

structure Tested (s : Text) (valid : Bool) (xs : List Cell) : Prop where
  count : 0 < xs.length ∧ xs.length ≤ 120
  rows : Loop s valid xs

def verify (valid : Bool) (xs : List Cell) :=
  decide (0 < xs.length ∧ xs.length ≤ 120) && xs.all (check valid)

theorem tested {s valid xs} (loc : Accepted s) (ok : verify valid xs = true) : Tested s valid xs := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have all := ok.2
  clear ok
  induction xs with
  | nil => exact .endOfRows
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    have run (b : Bool) : CallsOn s b valid c :=
      ⟨singletonRequest loc b,judged all.1 true,judged all.1 false⟩
    exact .invoke ⟨run false,run true⟩ (ih all.2)

def missing : NumberUnit.Input := ⟨.money,none,none⟩

structure Missing (s : Text) (b : Bool) : Prop where
  locales : Singleton s b
  stopped : (NumberUnit.run missing).reads = ["style","currency"]
  outcome : Executed missing .noCurrency

theorem missingCode {s} (ok : Accepted s) (b : Bool) : Missing s b :=
  ⟨singletonRequest ok b,rfl,NumberUnit.executes rfl⟩

end JsProof.Objects.Intl.CurrencyBase
