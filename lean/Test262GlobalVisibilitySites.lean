import Test262GlobalVisibilityBinding
import Test262ConstantSites

/-!
ECMA-262 §§19.1–4. Resolve all names in the parsed program against the shared standard global binding table. No probe may resolve to an injected script, function or eval binding. The projected ordinary global contains precisely the requested sites, with eval added by its caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

open Constants (Addresses Site Identity)
def ascii (s : String) : Text := (bytes s).map Char.toNat
def label (k : Text) : String := String.ofList (k.map Char.ofNat)

def Free (k : Text) : Prop :=
  k ≠ ascii "evalStr" ∧ k ≠ ascii "test" ∧ k ≠ ascii "arguments" ∧ k ≠ ascii "x"

instance (k : Text) : Decidable (Free k) := by unfold Free;infer_instance

def identify (k : Text) : Option Site :=
  if ascii (label k) = k ∧ Free k then Constants.siteAt ["this"] (label k)
  else none

def Known (keys : List Text) := ∀ k ∈ keys, ∃ s, identify k = some s

def valid : List Text → Bool
  | [] => true
  | k::ks => (identify k).isSome && valid ks

theorem valid_iff {keys} : valid keys = true ↔ Known keys := by
  induction keys with
  | nil => exact ⟨fun _ k mem => (nomatch mem),fun _ => rfl⟩
  | cons k ks ih =>
    rw [valid,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨yes,tail⟩ a m
      cases m with
      | head =>
        cases hit : identify k with
        | none => rw [hit] at yes;cases yes
        | some s => exact ⟨s,rfl⟩
      | tail _ rest => exact tail _ rest
    · intro all
      obtain ⟨s,hit⟩ := all k (.head _)
      exact ⟨by rw [hit];rfl,fun q m => all q (.tail _ m)⟩

theorem identified {k s} (ok : identify k = some s) :
    ascii (label k) = k ∧ Free k ∧ Constants.siteAt ["this"] (label k) = some s := by
  unfold identify at ok
  split at ok
  · next eq => exact ⟨eq.1,eq.2,ok⟩
  · cases ok

theorem nonnull (ids : Addresses) (s : Site) :
    s.slot.value ids ≠ .primitive .null := by
  cases slot : s.slot <;> intro bad <;> cases bad

def installed (ids : Addresses) (o : Object) (k : Text) (s : Site) :=
  o.own (.string k) = some (s.descriptor ids)

def table (ids : Addresses) : List Text → Object
  | [] => {}
  | k::ks =>
    let o := table ids ks
    match identify k with
    | none => o
    | some site => o.put (.string k) (site.descriptor ids)

theorem table_plain (ids : Addresses) (keys : List Text) :
    (table ids keys).prototype = none ∧ (table ids keys).extensible = true := by
  induction keys with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih => rw [table]; cases identify k <;> exact ih

theorem table_contains {k : Text} {keys : List Text} {s : Site} (ids : Addresses)
    (mem : k ∈ keys) (site : identify k = some s) : installed ids (table ids keys) k s := by
  unfold installed
  induction keys with
  | nil => cases mem
  | cons a rest ih =>
    rw [table]
    by_cases eq : k = a
    · subst a;rw [site]; exact Object.own_put _ _ _
    · have tail : k ∈ rest := by cases mem with
                                      | head => exact False.elim (eq rfl)
                                      | tail _ m => exact m
      cases seen : identify a with
      | none => exact ih tail
      | some site =>
        exact (Object.own_put_other _ (fun h => eq (Key.string.inj h)) _).trans (ih tail)

theorem table_fresh {k : Text} (ids : Addresses) (keys : List Text) (reserved : ¬ Free k) :
    (table ids keys).own (.string k) = none := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    rw [table]
    cases seen : identify a with
    | none => exact ih
    | some site =>
      have ne : k ≠ a := by
        rintro rfl
        exact reserved (identified seen).2.1
      exact (Object.own_put_other _ (fun h => ne (Key.string.inj h)) _).trans ih

def Installed (ids : Addresses) (h : Store) (i : ObjectId) (tests : List Text) :=
  ∀ k ∈ tests, ∃ s o, identify k = some s ∧ h.node i = some o ∧ installed ids o k s

theorem Installed.hidden (ok : Installed ids h i tests) : Hidden h i tests := by
  intro k mem visible
  obtain ⟨s,o,_,node,entry⟩ := ok k mem
  have wrong := (own_visible node entry).mp visible
  cases wrong

def Readable (ids : Addresses) (h : Store) (i : ObjectId) (k : Text) :=
  ∃ s, identify k = some s ∧ Free k ∧
    s.slot.value ids ≠ .primitive .null ∧
    ∀ call, Get call h i (.string k) (.object i) 1 (.normal (s.slot.value ids),h)

theorem Installed.read (ok : Installed ids h i tests) (mem : k ∈ tests) :
    Readable ids h i k := by
  obtain ⟨s,o,site,node,entry⟩ := ok k mem
  exact ⟨s,site,(identified site).2.1,nonnull ids s,fun _ => ⟨_,.own node entry,.data⟩⟩

end JsProof.Test262.GlobalVisibility
