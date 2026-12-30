import ObjectIntlResolvedArray

/-!
ECMA-402 §9.2.9 FilterLocales applies the matcher to a singleton for
each *requested* tag. We need exactly two observable facts in the
two-element case. Neither a particular data set nor a match for zxx
is built into the language model. On a host with a different choice
these conditional witnesses do not certify the corresponding checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Availability
open Values (Text)
open Canonical (Tags add)
open ResolvedRequest (Resolution Normalize collect)
open Filter (Choice Match)

def zxx : Text := Options.ascii "zxx"
def request (tag : Text) (pair : Bool) : Tags :=
  if pair then [tag,zxx] else [tag]

def Separate (tag : Text) (pair : Bool) : Prop :=
  pair = true → tag ≠ zxx

def Stable (f : Normalize) (tag : Text) (pair : Bool) : Prop :=
  f tag = some tag ∧ (pair = true → f zxx = some zxx)

def Singletons (m : Match) (c : Choice) (tag : Text) (pair : Bool) : Prop :=
  Filter.filter m c.name [tag] = [tag] ∧
    (pair = true → Filter.filter m c.name [zxx] = [])

structure Data (d : Resolution) (m : Match) (c : Choice) (pair : Bool) : Prop where
  separate : Separate d.tag pair
  normalized : Stable d.normalize d.tag pair
  answers : Singletons m c d.tag pair

theorem add_new {t : Text} (ne : t ≠ zxx) : add [t] zxx = [t,zxx] := by
  have fresh : ¬ Canonical.admitted zxx [t] = true := by
    intro bad
    have mem := Canonical.admits bad
    have eq : zxx = t := List.mem_singleton.mp mem
    exact ne eq.symm
  rw [add,ite_eq_right fresh]
  rfl

theorem canonicalized {f : Normalize} {tag : Text} {pair : Bool}
    (sep : Separate tag pair) (stable : Stable f tag pair) :
    collect f [] (request tag pair) = some (request tag pair) := by
  cases pair with
  | false => exact ResolvedRequest.repeated stable.1 0
  | true =>
    change collect f [] [tag,zxx] = _
    rw [collect,stable.1]
    change collect f [tag] [zxx] = _
    rw [collect,stable.2 rfl]
    change collect f (add [tag] zxx) [] = _
    rw [add_new (sep rfl)]
    rfl

theorem iff_singletons {tag : Text} {pair : Bool} (sep : Separate tag pair)
    (m : Match) (c : Choice) :
    Filter.filter m c.name (request tag pair) = [tag] ↔ Singletons m c tag pair := by
  cases pair with
  | false => exact ⟨fun yes => ⟨yes,fun bad => nomatch bad⟩,fun yes => yes.1⟩
  | true =>
    have ne := Ne.symm (sep rfl)
    cases a : m c.name tag <;> cases b : m c.name zxx <;>
      simp [request,Singletons,Filter.filter,a,b,ne]

theorem implicit_uses_best_fit (m : Match) (tag : Text) (pair : Bool) :
    Singletons m .fit tag pair ↔ Singletons m .absent tag pair := .rfl

theorem unavailable {d : Resolution} {m : Match} {c : Choice} {pair : Bool}
    (sep : Separate d.tag pair) (no : ¬ Singletons m c d.tag pair) :
    Filter.filter m c.name (request d.tag pair) ≠ [d.tag] :=
  fun h => no ((iff_singletons sep m c).mp h)

theorem inputs (d : Resolution) (pair : Bool) :
    ∀ s ∈ request d.tag pair, Strings.allowed s = true := by
  intro s mem
  have short : Strings.allowed zxx = true := by decide
  cases pair with
  | false => cases mem with
    | head => exact d.input
    | tail _ bad => cases bad
  | true => cases mem with
    | head => exact d.input
    | tail _ rest => cases rest with
      | head => exact short
      | tail _ bad => cases bad

end JsProof.Objects.Intl.Availability
