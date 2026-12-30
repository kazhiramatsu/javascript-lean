import ObjectIntlDisplayVariantsSpelling

/-!
Prove that omitted subtag positions cannot capture the first variant as a script or a region. Later variants are appended to the current string rather than replacing an earlier suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)
open Language (language script region skip parts)
open DisplayCode (variants Valid wellFormed wellFormed_iff)

def put (w : Text) (tail : List Text) := if w = [] then tail else w::tail
def tail (s r : Text) (vs : List Text) := put s (put r vs)
def tag (l s r : Text) (vs : List Text) := encode l (tail s r vs)

def primary (l : Text) := word l && language l
def optScript (s : Text) := word s && (s.isEmpty || script s)
def optRegion (r : Text) := word r && (r.isEmpty || region r) && !script r
def remaining (w : Text) := word w && !script w && !region w

structure Base (l s r : Text) : Prop where
  initial : Good l
  accepted : language l = true
  second : Good s
  optional : s = [] ∨ script s = true
  third : Good r
  numeric : r = [] ∨ region r = true
  other : script r = false

theorem base {l s r} (a : primary l = true) (b : optScript s = true) (c : optRegion r = true) :
    Base l s r := by
  rw [primary,Bool.and_eq_true] at a
  rw [optScript,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff] at b
  rw [optRegion,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,
    Bool.not_eq_true'] at c
  exact ⟨a.1,a.2,b.1,b.2,c.1.1,c.1.2,c.2⟩

structure Ready (vs : List Text) : Prop where
  every : ∀ w ∈ vs, remaining w = true
  distinct : variants [] vs = true
  short : vs.length ≤ 10

theorem Ready.noScript {vs} (ready : Ready vs) :
    skip script vs = vs ∧ skip region vs = vs := by
  cases vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs =>
    have h := ready.every x (.head _)
    rw [remaining,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at h
    rw [skip,skip,h.1.2,h.2]
    exact ⟨rfl,rfl⟩

theorem skipped {l s r vs} (b : Base l s r) (ready : Ready vs) :
    skip region (skip script (tail s r vs)) = vs := by
  obtain ⟨scriptMiss,regionMiss⟩ := ready.noScript
  have after : skip region (put r vs) = vs := by
    rw [put]
    split
    · exact regionMiss
    next h => rw [skip,b.numeric.resolve_left h];rfl
  unfold tail put
  split
  · split
    · rw [scriptMiss,regionMiss]
    · rw [skip,b.other]
      rw [put,ite_eq_right (by assumption)] at after
      exact after
  next h =>
    rw [skip,b.optional.resolve_left h]
    exact after

theorem length_put (a v) : (put a v).length ≤ v.length+1 := by
  unfold put
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

theorem words_put {w ws} (yes : Good w) (rest : Words ws) : Words (put w ws) := by
  unfold put
  split
  · exact rest
  · intro q mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact yes
    · exact rest q later

theorem prepared {l s r vs} (b : Base l s r) (ready : Ready vs) :
    Words (tail s r vs) := by
  apply words_put b.second
  apply words_put b.third
  intro w mem
  have ok := ready.every w mem
  rw [remaining,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.1

theorem valid {l s r vs} (b : Base l s r) (ready : Ready vs) :
    Strings.allowed (tag l s r vs) = true ∧ Valid .language (tag l s r vs) := by
  have words := prepared b ready
  have short := Nat.le_trans (length_put s (put r vs))
    (Nat.succ_le_succ (Nat.le_trans (length_put r vs) (Nat.succ_le_succ ready.short)))
  refine ⟨bounded b.initial words short,wellFormed_iff.mp ?_⟩
  rw [wellFormed,DisplayCode.rest,tag,roundTrip b.initial words]
  exact Bool.and_eq_true _ _ |>.mpr ⟨b.accepted,by rw [skipped b ready];exact ready.distinct⟩

theorem put_end (x y xs) : put x (xs ++ [y]) = put x xs ++ [y] := by
  unfold put
  split <;> rfl

theorem continued (l s r vs v) :
    tag l s r (vs ++ [v]) = tag l s r vs ++ 45::v := by
  rw [tag,tag,tail,put_end r,put_end s,accumulates]
  rfl

end JsProof.Objects.Intl.DisplayVariants
