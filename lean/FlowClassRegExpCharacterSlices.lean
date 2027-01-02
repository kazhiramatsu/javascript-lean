import FlowClassRegExpCharacterProbe
import RegExpPropertyBlocks

/-! Encode each admitted point in order. The per-point test is separate
    from the Unicode match over the concatenated code units, where
    adjacent surrogate units may be decoded as a single code point. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.RegExp.Property.FlowMatch
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Code effect sequence fetch insist expectTrue Confirms isolate isolate_iff)
open Objects

def member (a : Atom) (n : Nat) :=
  decide (n < 0x110000) && decide (a.table.contains n = !a.negative)

theorem member_iff {a n} : member a n = true ↔ a.accepts n := by
  rw [member,Bool.and_eq_true_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact Iff.rfl

def encode (a : Atom) : List Nat → Code W Text
  | [] => .done []
  | n :: ns => (expectTrue (member a n)).bind fun _ =>
    (.done (Text.encode n) : Code W Text).bind fun units =>
    (encode a ns).bind fun tail => .done (units ++ tail)

theorem encode_iff {a ns s} {h t : W} :
    Runs machine (encode a ns) h s t ↔
      (∀ n ∈ ns, Atom.accepts a n) ∧ s = text ns ∧ t = h := by
  induction ns generalizing s with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact ⟨fun _ mem => (by cases mem),rfl,rfl⟩
    rintro ⟨_,rfl,rfl⟩
    exact .done
  | cons n ns ih =>
    rw [encode,Runs.bind_iff]
    constructor
    · rintro ⟨_,mid,first,rest⟩
      obtain ⟨yes,eq⟩ := (Confirms.test ..).run.mp first
      subst mid
      obtain ⟨_,_,head,more⟩ := Runs.bind_iff.mp rest
      cases head
      obtain ⟨_,_,tail,last⟩ := Runs.bind_iff.mp more
      cases last
      obtain ⟨each,rfl,same⟩ := ih.mp tail
      refine ⟨?_,rfl,same⟩
      intro x mem
      cases mem with
      | head => exact member_iff.mp yes
      | tail _ m => exact each x m
    rintro ⟨all,rfl,eq⟩
    subst t
    exact ⟨_,h,(Confirms.test ..).run.mpr ⟨member_iff.mpr (all n (.head _)),rfl⟩,
      .bind .done (.bind (ih.mpr ⟨fun x mem => all x (.tail _ mem),rfl,rfl⟩) .done)⟩

end JsProof.RegExp.Property.FlowMatch
