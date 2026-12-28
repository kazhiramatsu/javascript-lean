import ObjectRegExpBackward
import ObjectRegExpWalk
import ObjectRegExpExecute

/-! ECMA-262 (2025) §§22.2.2.4, 22.2.7.2. Exact UTF-16 lookbehind
with fixed strings and no registers. Mirror the assertion input and
its pattern, then use the backwards matcher's continuation discipline.
The suffix test below concerns the actual input before the cursor. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLiteralBehind
open Values (Text)
open Outcome (after Follows)
open RegExpContext (consume Consumed consume_iff walk walk_iff Tried reset)
open RegExpBehind (assertion start committed missed)
open RegExpCore (Cursor Matcher Forward Continue Hit sequence Code AnswerId commit Committed)
open RegExpUnit (Ops)

def word (q : Text) : Matcher := fun x k => (consume false q x).bind k

variable {x y : Cursor} {q s : Text}

theorem word_forward (q : Text) : Forward (word q) := by
  constructor
  · intro x k z ok
    obtain ⟨w,part,final⟩ := Assign.bind_some_iff.mp ok
    exact ⟨w,(consume_iff.mp part).effects.1,final⟩
  · intro x k t same
    rw [word,word]
    cases hit : consume false q x with
    | none => rfl
    | some y => exact same y (consume_iff.mp hit).effects.1

theorem spelling (ok : Consumed false q x y) : x.rest = q ++ y.rest := by
  induction ok with
  | nil => rfl
  | @next u tail c _ _ _ head same _ ih =>
    change c = u at same
    rw [head,List.cons_append,same]
    exact congrArg (List.cons u) ih

theorem consume_prefix (eq : x.rest = q ++ tail) : ∃ y, Consumed false q x y := by
  induction q generalizing x with
  | nil => exact ⟨x,.nil⟩
  | cons c q ih =>
    obtain ⟨y,used⟩ := ih (x := x.advance (q ++ tail)) rfl
    exact ⟨y,.next eq rfl used⟩

theorem suffix_iff : (∃ y, word q.reverse (start s x) some = some y) ↔
    ∃ before, s.take x.index = before ++ q := by
  constructor
  · rintro ⟨y,hit⟩
    obtain ⟨w,read,_⟩ := Assign.bind_some_iff.mp hit
    have rev := congrArg List.reverse (spelling (consume_iff.mp read))
    unfold start at rev
    dsimp only at rev
    rw [List.reverse_reverse,List.reverse_append,List.reverse_reverse] at rev
    exact ⟨_,rev⟩
  · rintro ⟨before,eq⟩
    have reversed : (start s x).rest = q.reverse ++ before.reverse := by
      change (s.take x.index).reverse = _
      rw [eq,List.reverse_append]
    obtain ⟨y,read⟩ := consume_prefix reversed
    exact ⟨y,Assign.bind_some_iff.mpr ⟨y,consume_iff.mpr read,rfl⟩⟩

theorem boundary (s q : Text) (x : Cursor) (k : Continue) :
    let m := word q.reverse
    let yes := assertion s true m x k
    let no := assertion s false m x k
    ((∃ a, s.take x.index = a ++ q) ∧ yes = k x ∧ no = none) ∨
    (¬ (∃ a, s.take x.index = a ++ q)) ∧ yes = none ∧ no = k x := by
  cases hit : word q.reverse (start s x) some with
  | none =>
    refine .inr ⟨?_,missed (m := word q.reverse) (s := s) (x := x) hit k⟩
    intro suffix
    obtain ⟨y,eq⟩ := suffix_iff.mpr suffix
    rw [hit] at eq
    cases eq
  | some y =>
    obtain ⟨w,read,same⟩ := Assign.bind_some_iff.mp hit
    cases same
    have slots : y.captures = x.captures := (consume_iff.mp read).effects.2.2
    have resetEq : reset x y = x := by rw [reset,slots]
    have pair := committed (m := word q.reverse) (s := s) (x := x) hit k
    rw [resetEq] at pair
    exact .inl ⟨suffix_iff.mp ⟨_,hit⟩,pair⟩

structure Rule where
  left : Text
  positive : Bool
  behind : Text
  right : Text
  deriving Lean.ToExpr

def Rule.compile (p : Rule) (s : Text) :=
  sequence (word p.left) (sequence (assertion s p.positive (word p.behind.reverse)) (word p.right))

theorem compiled (p : Rule) (s : Text) : Forward (p.compile s) :=
  (word_forward _).sequence ((RegExpBehind.forward _ _ _).sequence (word_forward _))

def Rule.find (p : Rule) (s : Text) := walk (p.compile s) false 0 s

theorem bounded (hit : Rule.find p s = some a) :
    a.start.index ≤ a.stop.index ∧ a.stop.index ≤ s.length := by
  have bounds := (walk_iff.mp hit).bounds (compiled p s)
  rw [Nat.zero_add] at bounds
  exact ⟨bounds.2.1.bounded.1,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq bounds.2.2)⟩

def header : Code := ⟨.empty,0,false,false,false⟩

variable {S : Type} {p : Rule} {ops : Ops S} {h : Heap S} {i : ObjectId}

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
    after (Strings.toNumber ops.strings t v) fun _ u => commit ops header s i (p.find s) u

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
    Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
      fun _ u result => ∃ r, Tried (p.compile s) false 0 s r ∧ Committed ops header s i r u result) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  have small : header.captures < Arrays.maxLength := by decide
  refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ u => ?_
  constructor
  · exact fun eq => ⟨_,walk_iff.mp rfl,(RegExpCore.commit_iff small).mp eq⟩
  · rintro ⟨r,selected,finish⟩
    rw [Rule.find,walk_iff.mpr selected]
    exact (RegExpCore.commit_iff small).mpr finish

end JsProof.Objects.RegExpLiteralBehind
