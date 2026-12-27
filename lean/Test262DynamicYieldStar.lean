import Test262DynamicYieldStarMachine

/-!
Strict and ordinary Script execution retain their incoming completion after the global declaration. No iterator is allocated by the Script, and no host callback is entered. A separate theorem relates a hypothetical later call and repeated next operations to every literal in the reader's exact body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicYieldStar
open Values

def check (source : String) := (read false source).isSome

theorem continued {α} (host : Host α) (s : α) (g : Global)
    (front tail : List Text) (start : Bool) :
    execute host {g with iterator := some (.active start (front ++ tail))} s
        (List.replicate front.length .next) =
      some ({g with iterator := some (.active (front.isEmpty && start) tail)},s) := by
  induction front generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have next := ih false
    rw [Bool.and_false] at next
    rw [List.length_cons,List.replicate_succ]
    exact next

structure Normal (strict : Bool) (d : Declaration) : Prop where
  slot : (ready strict d).function = some d
  dormant : (ready strict d).iterator = none
  completion : (ready strict d).result = if strict then some .directive else none
  unchanged : ∀ {α : Type} (host : Host α) (s : α),
    execute host (initial strict) s (code d) = some (ready strict d,s)

theorem normal (strict : Bool) (d : Declaration) : Normal strict d :=
  ⟨rfl,rfl,rfl,fun h s => registered h s strict d⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ d, Parsed strict source d ∧ Normal strict d

theorem both {source} (h : check source = true) : ∀ strict, Pass strict source := by
  unfold check at h
  cases ok : read false source with
  | none => rw [ok] at h;cases h
  | some d => exact fun strict => ⟨d,parsed ok strict,normal strict d⟩

theorem pass_iff {source strict} : Pass strict source ↔ check source = true := by
  constructor
  · rintro ⟨d,h,_⟩
    have ok := h.result
    unfold read at ok
    cases strict with
    | false => unfold check read;rw [ok];rfl
    | true =>
      rw [Runtime.tokenize_strict] at ok
      unfold check read;rw [ok];rfl
  · exact fun h => both h _

-- If the generator were subsequently called, even consuming *every*
-- element would still leave the host state unchanged. The next pull
-- must dispatch exactly the operand produced by iterator completion.
theorem Parsed.counterfactual {source strict d} (h : Parsed strict source d)
    {α} (host : Host α) (s : α) :
    let g := ready strict d
    let call := {g with iterator := some (.active true d.items)}
    let last := {g with iterator := some (.active false [])}
    execute host (initial strict) s (code d ++ [.invoke d.binding]) = some (call,s) ∧
    execute host call s (List.replicate d.items.length .next) = some (last,s) ∧
    yields host d.items.length (.active true d.items) s = some (d.items,.active false [],s) ∧
    pull host s (.active false []) = (do let t ← host missing s; pure (none,.completed,t)) := by
  have active : (d.items.isEmpty && true) = false := by
    cases e : d.items with
    | nil => exact False.elim (h.nonempty e)
    | cons => rfl
  have steps := continued host s (ready strict d) d.items [] true
  have values := through host s d.items [] true
  rw [List.append_nil,active] at steps values
  exact ⟨invoked host s strict d,steps,values,rfl⟩

end JsProof.Test262.DynamicYieldStar
