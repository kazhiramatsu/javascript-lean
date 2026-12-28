import Test262ComputedAccessAction

/-!
All groups share a heap and an event history. In setter programs each group begins with a source-bound counter initialization or reset. No accessor definition resets the counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

variable {S X : Type}

def fold (op : S → X → Option S) (s : S) : List X → Option S
  | [] => some s
  | x::tail => do fold op (← op s x) tail

inductive Steps (R : S → X → S → Prop) : S → List X → S → Prop
  | done : Steps R s [] s
  | next : R s x t → Steps R t xs final → Steps R s (x::xs) final

theorem fold_iff {op : S → X → Option S} {R : S → X → S → Prop}
    (step : ∀ {a x b}, op a x = some b ↔ R a x b) {s xs t} :
    fold op s xs = some t ↔ Steps R s xs t := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil => cases ok; exact .done
    | cons x xs ih =>
      cases hit : op s x with
      | none => rw [fold,hit] at ok; cases ok
      | some next =>
        rw [fold,hit] at ok
        exact .next (step.mp hit) (ih ok)
  · intro chain
    induction chain with
    | done => rfl
    | next first _ ih =>
      rw [fold,step.mpr first]
      exact ih

theorem Steps.each {R : S → X → S → Prop} {s xs t} (ok : Steps R s xs t)
    {x} (member : x ∈ xs) : ∃ before after, R before x after := by
  induction ok with
  | done => cases member
  | next event _ ih =>
    cases member with
    | head => exact ⟨_,_,event⟩
    | tail _ m => exact ih m

def reset (setter : Bool) (h : Store) : Store :=
  if setter then {h with extra := {h.extra with count := 0}} else h

def perform (setter : Bool) (h : Store) (g : Group) : Option Store := do
  let (f,base) ← begin (reset setter h) g
  let ready ← build setter f base g.entries
  fold (act f) ready g.operations

def Performed (setter : Bool) (h : Store) (g : Group) (last : Store) :=
  ∃ f base ready, begin (reset setter h) g = some (f,base) ∧
    build setter f base g.entries = some ready ∧ Steps (Step f) ready g.operations last

theorem perform_iff {setter h g last} :
    perform setter h g = some last ↔ Performed setter h g last := by
  constructor
  · intro ok
    cases init : begin (reset setter h) g with
    | none => rw [perform,init] at ok; cases ok
    | some pair =>
      obtain ⟨f,base⟩ := pair
      simp only [perform,init,Option.bind_eq_bind,Option.bind_some] at ok
      cases made : build setter f base g.entries with
      | none => rw [made] at ok; cases ok
      | some ready =>
        rw [made] at ok
        exact ⟨f,base,ready,init,made,(fold_iff act_iff).mp ok⟩
  · rintro ⟨f,base,ready,init,made,observed⟩
    simp only [perform,init,made,Option.bind_eq_bind,Option.bind_some]
    exact (fold_iff act_iff).mpr observed

end JsProof.Test262.ComputedAccess
