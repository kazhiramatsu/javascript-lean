import Test262StringSplitArray

/-! A complete comparison with an independently specified dense list
or a loop over the original string's charAt results. Both operands
of each comparison are primitive strings. Reading them has no effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSplit
open Objects
open Values (Text Datum)
open StringScripts (State World)

inductive Expected where
  | literal (xs : List Text)
  | units
  deriving Repr, Lean.ToExpr

structure Program where
  receiver : StringCalls.Input
  target : Target
  separator : Separator
  limit : Datum
  expected : Expected
  deriving Repr, Lean.ToExpr

def chars (s : Text) := s.map (fun u => [u])

theorem char (s : Text) (i : Nat) (hi : i < (chars s).length) (bound : i < s.length) :
    (chars s)[i] = [s[i]] := by
  induction s generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ bound)
  | cons x s ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ bound)

def zero (h : World) (i : ObjectId) (xs : List Text) :=
  match xs with
  | [] => match lookup h (.object i) (Assign.indexKey 0) with
    | some (.normal .undef,_) => true
    | _ => false
  | _ => true

def compare (h : World) (i : ObjectId) (v : Objects.Value) (xs : List Text) : Expected → Bool
  | .literal ref => decide (xs = ref) && zero h i xs
  | .units => match StringCalls.contents h v,lookup h v (PrimitiveHome.key "charAt") with
    | some s,some (.normal f,_) => decide (f = charFn ∧ xs = chars s)
    | _,_ => false

inductive Compared (h : World) (i : ObjectId) (v : Objects.Value) (xs : List Text) : Expected → Prop where
  | literal : xs = ref → (xs = [] → Lookup h (Assign.indexKey 0) .undef (.object i) h) →
      Compared h i v xs (.literal ref)
  | units : StringCalls.contents h v = some s →
      Lookup h (PrimitiveHome.key "charAt") charFn v h →
      xs.length = s.length →
      (∀ i (hi : i < xs.length),
        Strings.Point.charAt.answer s (.natural i) = .text xs[i]) →
      Compared h i v xs .units

theorem stable (ok : Lookup h k f v u) : h = u := by
  cases ok with
  | object read | primitive _ read =>
    obtain ⟨_,_,hit⟩ := read
    generalize Option.map _ _ = prop at hit
    cases hit
    all_goals rfl

theorem compared (ok : compare h i v xs ref = true) : Compared h i v xs ref := by
  cases ref with
  | literal =>
    obtain ⟨eq,empty⟩ := (Bool.and_eq_true ..).mp ok
    refine .literal (of_decide_eq_true eq) ?_
    intro nil
    subst xs
    rw [zero] at empty
    split at empty
    next t call =>
      have read := looked call
      cases stable read
      exact read
    next => cases empty
  | units =>
    rw [compare] at ok
    split at ok
    next s f t read call =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
      have fn := looked call
      cases stable fn
      have size : (chars s).length = s.length := by unfold chars; rw [List.length_map]
      refine .units read fn size ?_
      intro i hi
      have bound := hi
      rw [size] at bound
      rw [(Strings.one_unit bound).1]
      exact congrArg Datum.text (char s i hi bound).symm
    next => cases ok

def run (p : Program) : Option Bool := do
  let (r,h) ← p.receiver.eval initial
  let t ← borrow h r p.target
  let (xs,w) ← apply t r p.separator p.limit
  let (i,u) ← create w xs
  return compare u i r xs p.expected

def check (p : Program) : Bool := (run p).getD false

def Verified (p : Program) :=
  ∃ r h t xs w i u, p.receiver.eval initial = some (r,h) ∧
    Borrow h r p.target t ∧ Applied t r p.separator p.limit xs w ∧
    Created w xs i u ∧ (∃ o, u.node i = some o ∧ Dense o xs) ∧ Compared u i r xs p.expected

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have hit : run p = some true := by
    unfold check at ok
    cases eq : run p with
    | none => rw [eq] at ok;cases ok
    | some b => rw [eq] at ok;exact congrArg some ok
  obtain ⟨⟨r,h⟩,recv,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨t,bind,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨xs,w⟩,out,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,u⟩,alloc,eq⟩ := Assign.bind_some_iff.mp rest
  have fresh := created alloc
  exact ⟨r,h,t,xs,w,i,u,recv,borrowed bind,applied out,fresh,unchanged fresh,
    compared (Option.some.inj eq)⟩

end JsProof.Test262.StringSplit
