import ObjectStringNormalize
import ObjectIntlCollatorSortCall

/-!
ECMA-402 §10.3.3.2 mandates positive zero for distinct strings that
are canonically equivalent. This sufficient rule is independent of locale
and tailoring. No conclusion is drawn for other equal-strength pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorEqual
open Values (Text Number)
open Strings.Normalization

def sameUnits : Text → Text → Bool
  | [],[] => true
  | x::xs,y::ys => decide (x = y) && sameUnits xs ys
  | _,_ => false

theorem same_iff {s t : Text} : sameUnits s t = true ↔ s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons x xs => constructor <;> intro h <;> cases h
  | cons y ys ih =>
    cases t with
    | nil => constructor <;> intro h <;> cases h
    | cons x xs =>
      rw [sameUnits,Bool.and_eq_true,decide_eq_true_eq,ih,List.cons.injEq]

def distinct (s t : Text) : Bool :=
  if sameUnits s t then false else
  match normalize 12 .nfd s,normalize 12 .nfd t with
  | some left,some right => sameUnits left right
  | _,_ => false

structure Equivalent (s t : Text) : Prop where
  different : s ≠ t
  nfd : ∃ w, Normalized .nfd s w ∧ Normalized .nfd t w

theorem decomposed {s t} (ok : distinct s t = true) : Equivalent s t := by
  rw [distinct] at ok
  split at ok
  · contradiction
  next ne =>
    cases x : normalize 12 .nfd s with
    | none => rw [x] at ok;cases ok
    | some a =>
      cases y : normalize 12 .nfd t with
      | none => rw [x,y] at ok;cases ok
      | some b =>
        rw [x,y] at ok
        have e : a = b := same_iff.mp ok
        rw [← e] at y
        exact ⟨fun equal => ne (same_iff.mpr equal),a,normalized x,normalized y⟩

/-- ECMA-402's required projection of every permitted locale comparison. -/
def Canonical (cmp : Compare.Comparator) : Prop :=
  ∀ s t, Equivalent s t → cmp s t = Number.ofNat 0

structure Equal (s t : Text) : Prop where
  witness : Equivalent s t
  bound : ∀ o : CollatorSort.Order, Canonical o.compare →
    ∀ (ops : Strings.Ops Unit) h receiver,
      CollatorSort.invoke ops h o receiver (Compare.text s) (Compare.text t) =
        some (.normal (Number.ofNat 0),h)
  sameValue : ∀ cmp, Canonical cmp → (cmp s t).sameValue (Number.ofNat 0) = true

theorem compared {s t} (p : Strings.allowed s = true) (q : Strings.allowed t = true)
    (ok : distinct s t = true) : Equal s t := by
  have eq := decomposed ok
  refine ⟨eq,?_,?_⟩
  · intro o canonical ops h receiver
    rw [CollatorSort.invoke,Compare.asText p]
    change Outcome.after (Strings.toText ops h (Compare.text t)) _ = _
    rw [Compare.asText q]
    change some (Completion.normal (o.compare s t),h) = _
    rw [canonical s t eq]
  · intro cmp canonical
    rw [canonical s t eq];rfl

end JsProof.Objects.Intl.CollatorEqual
