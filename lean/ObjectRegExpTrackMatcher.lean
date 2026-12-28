import ObjectRegExpTrackSyntax
import ObjectRegExpTrackReference

/-! Continuation-based disjunction and exact repetition. A later
failure retries the next alternative from the original state. Before
each mandatory iteration, including the first, clear precisely the
capture numbers of the quantified term. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open Values (Text)
open RegExpNames (Names)

def repeatExactly (offset count : Nat) (body : Matcher) : Nat → Matcher
  | 0 => fun x k => k x
  | n+1 => fun x k => body (x.clear offset count) fun y => repeatExactly offset count body n y k

def choose (left right : Matcher) (x : State) (k : Continuation) : Reply :=
  match left x k with
  | some none => right x k
  | other => other

theorem retry (fail : left x k = some none) :
    choose left right x k = right x k := by rw [choose,fail]

theorem cut (ok : left x k ≠ some none) :
    choose left right x k = left x k := by
  rw [choose]
  split
  next eq => exact False.elim (ok eq)
  next => rfl

def compile (s : Text) (ns : Names) : Nat → Term → Matcher
  | _,.empty => fun x k => k x
  | _,.literal c => advance s [c]
  | _,.back key => reference s ns key
  | i,.capture _ p => fun x k => compile s ns (i+1) p x fun y => k (x.store i y)
  | i,.seq p q => fun x k => compile s ns i p x fun y =>
      compile s ns (i+p.names.length) q y k
  | i,.alt p q => choose (compile s ns i p) (compile s ns (i+p.names.length) q)
  | i,.times n p => repeatExactly i p.names.length (compile s ns i p) n

theorem iteration (n : Nat) :
    compile s ns i (.times (n+1) p) x k =
      compile s ns i p (x.clear i p.names.length) (fun y => compile s ns i (.times n p) y k) :=
  rfl

theorem loop_forward (body : Forward s m) : Forward s (repeatExactly i count m n) := by
  induction n with
  | zero => exact fun x ok k z yes => ⟨_,ok,Nat.le_refl _,yes⟩
  | succ n ih =>
    intro x ok k z yes
    rw [repeatExactly] at yes
    obtain ⟨y,valid,le,rest⟩ := body _ (ok.clear _ _) _ _ yes
    obtain ⟨u,h,l,done⟩ := ih y valid _ _ rest
    exact ⟨u,h,Nat.le_trans le l,done⟩

theorem compile_forward (p : Term) (i : Nat) : Forward s (compile s ns i p) := by
  induction p generalizing i with
  | empty => exact fun x ok k z yes => ⟨_,ok,Nat.le_refl _,yes⟩
  | literal => exact advance_forward
  | back => exact reference_forward
  | times n p ih => exact loop_forward (ih _)
  | capture key p ih =>
    intro x ok k z yes
    rw [compile] at yes
    obtain ⟨y,valid,le,rest⟩ := ih (i+1) x ok _ _ yes
    exact ⟨_,valid.store le i,le,rest⟩
  | seq p q hp hq =>
    intro x ok k z yes
    rw [compile] at yes
    obtain ⟨y,valid,le,rest⟩ := hp i x ok _ _ yes
    obtain ⟨w,h,l,done⟩ := hq _ y valid _ _ rest
    exact ⟨w,h,Nat.le_trans le l,done⟩
  | alt p q hp hq =>
    intro x ok k z yes
    rw [compile] at yes
    cases eq : compile s ns i p x k with
    | none =>
      rw [choose,eq] at yes
      cases yes
    | some a =>
      cases a with
      | none => rw [retry eq] at yes;exact hq _ _ ok _ _ yes
      | some y => rw [choose,eq] at yes;cases yes;exact hp i x ok k _ eq

end JsProof.Objects.RegExpTracks
