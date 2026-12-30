import ObjectIntlCollatorSortRank
import ObjectIntlBound

/-!
ECMA-402 §§10.3.3 and 20.1.1. Getter caching and bound captures
are separate from the ordinary-array heap. A detached invocation ignores
its receiver. String.prototype.localeCompare also converts both texts,
then forwards the original locales and options to its fresh constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open Values (Text Number)
variable {S : Type} {domain : List Value} {x y : Value}

def Inputs (domain : List Value) : Prop :=
  ∀ x ∈ domain, ∃ s, x = Compare.text s ∧ Strings.allowed s = true

def Sign (o : Order) (domain : List Value) (x y : Value) : Prop :=
  let result := o.compare (chars x) (chars y)
  result.isNaN = false ∧
  result.le (Number.ofNat 0) = ArraySort.le (rating o domain x) (rating o domain y) ∧
  result.lt (Number.ofNat 0) = !ArraySort.le (rating o domain y) (rating o domain x)

theorem sign (o : Order) (a : x ∈ domain) (b : y ∈ domain) : Sign o domain x y := by
  have iffB {p q : Bool} (eq : p = true ↔ q = true) : q = p := by
    cases p <;> cases q
    · rfl
    · cases eq.mpr rfl
    · cases eq.mp rfl
    · rfl
  exact ⟨o.numeric ..,iffB (embeds (x:=x) b),(o.sign ..).trans
    (congrArg Bool.not (iffB (embeds (x:=y) a)))⟩

def invoke (ops : Strings.Ops S) (h : Heap S) (o : Order)
    (_this x y : Value) :=
  Outcome.after (Strings.toText ops h x) fun a t =>
    Outcome.after (Strings.toText ops t y) fun b u =>
      some (.normal (o.compare a b),u)

structure CallsAs (o : Order) (domain : List Value) : Prop where
  signs : ∀ x ∈ domain, ∀ y ∈ domain, Sign o domain x y
  detached : ∀ (ops : Strings.Ops Unit) h self, ∀ x ∈ domain, ∀ y ∈ domain,
    invoke ops h o self x y = some (.normal (o.compare (chars x) (chars y)),h)
  locale : ∀ (ops : Strings.Ops Unit) h loc opts, ∀ x ∈ domain, ∀ y ∈ domain,
    ∀ next : Compare.Next Unit Number, Compare.run ops h x [y,loc,opts] next =
      next (chars x) (chars y) loc opts h

theorem callsAs (o : Order) (ok : Inputs domain) : CallsAs o domain := by
  refine ⟨fun _ m _ n => sign o m n,?_,?_⟩
  · intro ops h self a x b y
    obtain ⟨s,rfl,ps⟩ := ok a x
    obtain ⟨t,rfl,pt⟩ := ok b y
    rw [invoke,Compare.asText ps]
    change Outcome.after (Strings.toText ops h (Compare.text t)) _ = _
    rw [Compare.asText pt];rfl
  · intro ops h loc opts a x b y next
    obtain ⟨s,rfl,ps⟩ := ok a x
    obtain ⟨t,rfl,pt⟩ := ok b y
    exact Compare.converted (args:=[Compare.text t,loc,opts])
      rfl (Compare.asText ps ops h) (Compare.asText pt ops h) next

def Cached : Prop :=
  ∀ (h : Bound.State) proto fp, ∀ mode fallback,
    let (i,s) := Bound.create .collator proto h
    ∃ f t, Bound.getter .collator fp mode fallback (.object i) s = (.normal (.object f),t) ∧
       s.node f = none ∧ t.extra.captures f = some (.collator,i) ∧
       ∀ mode' fallback', Bound.getter .collator fp mode' fallback' (.object i) t =
         (.normal (.object f),t)

theorem cached : Cached := by
  intro h proto fp mode fallback
  exact Bound.repeated (Bound.created .collator proto h).2.2 fp mode fallback

end JsProof.Objects.Intl.CollatorSort
