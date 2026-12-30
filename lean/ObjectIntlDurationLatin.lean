import ObjectIntlDurationLatinDigits

/-!
Scope the data-driven renderer to at most two groups, so the only list-pattern input is the unit pair template. The checker derives each rounded decimal and every group. It does not consult a DurationFormat result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Latin
open Values (Text)

def env (d : Data) : Environment := ⟨parts d,nonempty d,fun _ _ _ _ => d.pair⟩

def accepts : Piece → Bool
  | .separator _ => true
  | .number n => valid n

inductive Ready : Piece → Prop where
  | separator : Ready (.separator s)
  | number : Correct n → Ready (.number n)

theorem ready {x} (yes : accepts x = true) : Ready x := by
  cases x with
  | separator => exact .separator
  | number => exact .number (correct yes)

def supported (p : Plan) : Bool :=
  decide (p.style = .short ∧ p.blocks.length ≤ 2) &&
    p.blocks.all (fun g => g.all accepts)

structure Supported (p : Plan) : Prop where
  style : p.style = .short
  size : p.blocks.length ≤ 2
  all : ∀ g ∈ p.blocks, ∀ x ∈ g, Ready x

theorem support {p} (yes : supported p = true) : Supported p := by
  rw [supported,Bool.and_eq_true] at yes
  have shape := of_decide_eq_true yes.1
  refine ⟨shape.1,shape.2,?_⟩
  intro g hit v member
  have row := (Values.checked_all _ _).mp yes.2 g hit
  exact ready ((Values.checked_all _ _).mp row v member)

def observed (d : Data) (p : Plan) := render (Spec.parts (env d) p)

def check (d : Data) (seps : Separators) (s : Styles.Slots) (v : Record) (out : Text) :=
  let p := Spec.build seps s v
  supported p && decide (observed d p = out)

structure Formatted (d : Data) (seps : Separators) (s : Styles.Slots) (v : Record) (out : Text) : Prop where
  derived : ∃ p, Spec.build seps s v = p ∧ Supported p ∧
    Consumed (buckets (env d) p) (list (env d) p) (Spec.parts (env d) p) ∧
    observed d p = out

theorem formatted {d seps s v out} (ok : check d seps s v out = true) :
    Formatted d seps s v out := by
  rw [check] at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  exact ⟨_,rfl,support ok.1,(expansion _ _).1,of_decide_eq_true ok.2⟩

theorem unique {d seps s v x y} (a : Formatted d seps s v x)
    (b : Formatted d seps s v y) : x = y := by
  obtain ⟨_,rfl,_,_,r⟩ := a.derived
  obtain ⟨_,rfl,_,_,q⟩ := b.derived
  exact r.symm.trans q

theorem truncation {n : NumberCall} {lo hi}
    (p : n.precision = some (lo,hi)) :
    Round.Fixed .trunc (input n) ⟨lo,hi⟩ 1 (raw n) := by
  have fixed : Round.Fixed (direction n) (input n) (limits n) 1 (raw n) :=
    Round.fixedDone _ _ _ (Nat.succ_pos _)
  rw [direction,limits,p] at fixed
  exact fixed

theorem noGrouping {n : NumberCall} (clock : Styles.numeric n.style = true) :
    GroupDigits.groups (group n) 3 (digits n).whole = [(digits n).whole] := by
  rw [group,NumberCall.withGrouping,clock]
  rfl

end Latin

end JsProof.Objects.Intl.Duration.Render
