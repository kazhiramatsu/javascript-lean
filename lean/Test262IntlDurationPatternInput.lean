import Test262IntlDurationPatternSyntax
import Test262IntlDurationStylesReturn
import ObjectIntlDurationAgreement

/-!
Construct all data fields without accessors. The reference helper uses direct reads with a zero fallback. The method instead converts Number values in ToDurationRecord order and must reach the same integer record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPattern
open Values Objects


open Intl.Duration (Axis Record Store)
open Intl.Duration.Styles (Form)
open Intl.Digits.Access (Entries literal)
open IntlUnboundMethods (installed ops)
open IntlBrand (r)

def data (xs : Fields) : Entries :=
  xs.map (fun p => (p.1.name, .primitive (.number (.ofInt p.2))))

def value (xs : Fields) (k : Axis) : Int :=
  ((xs.find? (fun p => p.1 == k)).map Prod.snd).getD 0

def direct (xs : Fields) : Record :=
  ⟨value xs .years,value xs .months,value xs .weeks,value xs .days,value xs .hours,
    value xs .minutes,value xs .seconds,value xs .milliseconds,value xs .microseconds,
    value xs .nanoseconds⟩

open Iteration.Proposal (integer integral)
open JsProof.Test262.NumberOps (Exact)

def reads (xs : Fields) (k : Axis) :=
  Intl.Digits.Access.peek (literal (data xs)) k.name

def sameRead (xs : Fields) (k : Axis) : Bool :=
  match reads xs k with
  | .primitive .undef => decide (value xs k = 0)
  | .primitive (.number n) => decide (integer (.number n) = some (value xs k))
  | _ => false

def Read (xs : Fields) (k : Axis) :=
  (reads xs k = .undef ∧ value xs k = 0) ∨
  ∃ n : Number, reads xs k = .primitive (.number n) ∧ Exact (.number n) (value xs k)

theorem read {xs k} (ok : sameRead xs k = true) : Read xs k := by
  rw [sameRead] at ok
  cases h : reads xs k with
  | object | symbol => rw [h] at ok; cases ok
  | primitive p =>
    rw [h] at ok
    cases p with
    | undef => exact .inl ⟨h,of_decide_eq_true ok⟩
    | number n => exact .inr ⟨n,h,integral.mp (of_decide_eq_true ok)⟩
    | _ => cases ok

def valid (xs : Fields) :=
  Intl.Duration.Render.Helper.table.all (sameRead xs) &&
  match Intl.Duration.evaluate (data xs) with
  | some ⟨reads,.ok d⟩ => decide (reads = Intl.Duration.order ∧ d = direct xs)
  | _ => false

def cfg (p : Program) : IntlDurationStyles.Bag :=
  let base : Entries := match p.style with
    | some f => [("style",Intl.Duration.Styles.text f.name)]
    | none => []
  let hours : Entries := if p.always then [("hoursDisplay",Intl.Duration.Styles.text "always")] else []
  let entries := base ++ hours
  if entries.isEmpty then none else some entries

def target (parts : Bool) := IntlDurationReject.api parts
def heap (parts : Bool) := (target parts).created
def inserted (parts : Bool) (xs : Fields) := Intl.Duration.extend (heap parts) (data xs)

structure Invoked (parts : Bool) (xs : Fields) : Prop where
  directReads : ∀ k ∈ Intl.Duration.Render.Helper.table, Read xs k
  origin : Intl.instanceAt ops (fun _ => r.holder) r.ctor (target parts).frame =
    some (.normal 11,heap parts)
  method : ∀ call, Get call (inserted parts xs) 11 (GeneratorMeta.key (target parts).name)
    (.object 11) 2 (.normal (.object r.function),inserted parts xs)
  brand : ∀ A (k : Intl.Entry.After Unit A),
    let args := [Objects.Value.object (heap parts).nodes.length]
    Intl.enter (target parts).slots (target parts).service.name (.object 11) args
      (inserted parts xs) k = k 11 args (inserted parts xs)
  input : Intl.Duration.Reached (heap parts) (data xs) ⟨Intl.Duration.order,.ok (direct xs)⟩
  helper : ∀ call ks, Intl.Digits.Access.Walk call (inserted parts xs)
    (heap parts).nodes.length (literal (data xs)) ks

theorem invoked {xs : Fields} (ok : valid xs = true) (parts : Bool) : Invoked parts xs := by
  have ready := IntlDurationReject.stable (target parts)
  have after := ready.allocate (literal (data xs))
  rw [valid,Bool.and_eq_true] at ok
  refine ⟨fun _ mem => read ((checked_all _ _).mp ok.1 _ mem),?_,?_,fun _ k => Intl.accepts ((installed _).branded IntlBrand.empty) k,?_,?_⟩
  · cases parts <;> rfl
  · exact fun _ => ⟨_,.parent after.receiver rfl rfl (.own after.parent (Object.own_put _ _ _)),.data⟩
  · apply Intl.Duration.reached _ ready.root
    have ok := ok.2
    cases hit : Intl.Duration.evaluate (data xs) with
    | none => rw [hit] at ok; cases ok
    | some report =>
      obtain ⟨names,answer⟩ := report
      rw [hit] at ok
      cases answer with
      | error => cases ok
      | ok d =>
        have eq : names = Intl.Duration.order ∧ d = direct xs := of_decide_eq_true ok
        rw [eq.1,eq.2]
  · exact fun call ks => Intl.Digits.Access.walk call after.root
      (Heap.node_allocate _ _) (Intl.Digits.Access.plain _) ks

end JsProof.Test262.IntlDurationPattern
