import Test262RegExpGlyph

/-! A symbolic execution of exec for a fresh, non-global, single
unit pattern and the one-unit subject. Allocation of a match array
follows lastIndex conversion. Its element zero is read afterwards. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGlyph
open Objects
open Values (Text Number)
open StringFlags (Realm create)
open StringScripts (World getter)
open RegExpSteps (ops)
open RegExpCore (Hit array)
open RegExpGuard (Called Skipped)
open RegExpContext (Invoked)
open Objects.RegExpContext (Tried)

def hit (c : Nat) : Hit := ⟨⟨0,[c],[]⟩,⟨1,[],[]⟩⟩
def result (c : Nat) (h : World) := h.allocate (array ops.arrayPrototype [c] 0 (hit c))
def afterRow (r : Realm) (c : Nat) : Realm :=
  let t := (create r []).2
  {t with heap := (result c t.heap).2}

theorem selected (c : Nat) (n : Number) :
    (literal c).rule.Selected [c] n (some (hit c)) := by
  apply Tried.found
  change (if (decide (c = c) || (false && _) || false) = true then some _ else none) = _
  rw [decide_eq_true rfl];rfl

theorem permitted (small : c < 65536) : Strings.allowed [c] = true := by
  change ((decide (c < 65536) && true) && true) = true
  rw [decide_eq_true small];rfl

theorem invocation (known : Frame h) (fresh : h.node i = some StringFlags.literal)
    (small : c < 65536) :
    Invoked (literal c).rule i .exec (.text [c]) h
      (.normal (some (result c h).1),(result c h).2) := by
  refine ⟨method known fresh,[c],h,
    Strings.coerce_iff.mp (Strings.MatchCreation.primitive (permitted small) ops.strings h),
    trivial,rfl,.normal (a := .primitive (.number .posZero)) (t := h) ?_ ?_⟩
  · exact ⟨_,.own fresh (d := .data (.primitive (.number .posZero)) true false false) rfl,.data⟩
  · exact .normal (Strings.coerce_iff.mp (show Strings.toNumber ops.strings h
      (.primitive (.number .posZero)) = some (.normal .posZero,h) from rfl))
      ⟨_,selected c _,(RegExpCore.materialize_iff (n:=0) (by decide)).mp rfl⟩

theorem skip (c : Nat) (h : World) :
    Skipped (result c h).2 (some (result c h).1) 0 [c] := by
  have node := h.node_allocate (array ops.arrayPrototype [c] 0 (hit c))
  have full := (RegExpCore.entries (n:=0) (by decide) ops.arrayPrototype [c] (hit c)).full
  have getZero : Get getter (result c h).2 (result c h).1 (Assign.indexKey 0)
      (.object (result c h).1) 3 (.normal (.primitive (.text [c])),(result c h).2) :=
    ⟨_,.own node full,.data⟩
  apply RegExpGuard.skipped
  apply decide_eq_true
  change RegExpGuard.mismatch _ _ _ _ = _
  rw [RegExpGuard.mismatch,StringMutation.read_iff.mpr getZero]
  change some (!decide (Values.Datum.text [c] = .text [c])) = some false
  rw [decide_eq_true rfl];rfl

def Step (r : Realm) (s : Text) (c : Nat) (u : Realm) :=
  ∃ i, Called r (request s) [c] (some i) u ∧ Skipped u.heap (some i) 0 [c]

theorem step {r : Realm} (known : Frame r.heap) (ok : valid s c = true) :
    Step r s c (afterRow r c) ∧ Frame (afterRow r c).heap := by
  have fresh := RegExpModifier.entered (create_rx known ok)
  have small := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have more : Frame (create r []).2.heap := known.grow StringFlags.literal
  exact ⟨⟨_,⟨_,_,_,fresh,invocation more fresh.receiver small,rfl⟩,skip _ _⟩,more.grow _⟩

end JsProof.Test262.RegExpGlyph
