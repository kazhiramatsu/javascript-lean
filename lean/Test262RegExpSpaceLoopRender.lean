import Test262RegExpSpaceLoopCollect

/-! Rendering a sole singleton match. A replacement without a
dollar sign expands literally, even if it contains a surrogate.
Read all material from the ordinary match array after the second
exec has already restored the RegExp cursor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (library text)
open RegExpReplace (Material Expands pick Extracted Replaced Rendered)
open RegExpSubstitution (budget)
open Strings.MatchCreation (primitive)

def plain (s : Text) := s.all (fun c => decide (c ≠ 36))

theorem literal {S : Type} (e : RegExpExec.Ops S) (s : Text) (m : Material)
    (g : Option ObjectId) (h : Heap S) (ok : plain t = true) :
    Expands e s m g t h (.normal t,h) := by
  induction t with
  | nil => exact .done
  | cons c cs ih =>
    obtain ⟨safe,rest⟩ := Bool.and_eq_true_iff.mp ok
    have fixed : pick s m g c cs = (.fixed [c],cs) := by
      delta pick
      exact ite_eq_right (of_decide_eq_true safe)
    exact .step (value := [c]) fixed rfl (ih rest)

def captured (u : Nat) : Material := ⟨[u],0,[],.undef⟩

theorem extracted (b : Bool) (small : u < 65536) :
    Extracted (ops b) budget 1 idx (matched 0 u) (.normal (captured u),matched 0 u) := by
  have read : RegExpExec.Read (ops b) (matched 0 u) idx RegExpExec.zeroKey
      (.normal (text [u]),matched 0 u) := RegExpExec.read_iff.mp rfl
  have len : RegExpReplace.NumberRead (ops b) (matched 0 u) idx Assign.lengthKey
      (.normal (.ofNat 1),matched 0 u) := RegExpReplace.number_iff.mp rfl
  have pos : RegExpReplace.NumberRead (ops b) (matched 0 u) idx RegExpUnit.indexKey
      (.normal (.ofNat 0),matched 0 u) := RegExpReplace.number_iff.mp rfl
  have converted := Strings.coerce_iff.mp
    (primitive (allowed small).1 (ops b).strings (matched 0 u))
  exact .normal len (.normal read (.normal converted (.normal pos
    (RegExpReplace.captures_iff.mp rfl))))

theorem rendered (b : Bool) (small : u < 65536) (ok : plain t = true) :
    Rendered (ops b) RegExpReplace.unboxed budget (.template t) [u] [idx] {}
      (matched 0 u) (.normal t,matched 0 u) := by
  have inserted : Replaced (ops b) RegExpReplace.unboxed [u] (captured u)
      (matched 0 u) (.template t) (.normal t,matched 0 u) :=
    Outcome.Follows.normal (RegExpReplace.Groups.absent)
      (literal (ops b) _ _ _ _ ok)
  have same : (RegExpReplace.Current.insert {} [u] (captured u) t).result [u] = t := by
    change t ++ [] = t
    rw [List.append_nil]
  rw [Rendered]
  refine .normal (.normal (extracted b small) (.normal inserted rfl)) ?_
  rw [Rendered,same]

end JsProof.Test262.RegExpSpaceLoop
