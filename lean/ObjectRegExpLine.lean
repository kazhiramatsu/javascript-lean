import ObjectRegExpRejected

/-! ECMA-262 (2025) §§12.3 and 12.9.5. At an InputElementRegExp
site, the two comment openings never enter the literal grammar.
A slash closes the token only outside a class and outside a
backslash sequence. All four line terminators are forbidden even
in the latter two positions. The pattern parser runs later. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLine
open Values (Text)

inductive Mode where
  | first | body | bracket | escaped (inside : Bool)
  deriving Repr, DecidableEq

inductive Action where
  | comment | close | more (next : Mode)
  deriving Repr, DecidableEq

def advance : Mode → Nat → Action
  | .first, 47 | .first, 42 => .comment
  | .body, 47 => .close
  | .bracket, 93 => .more .body
  | .bracket, 92 => .more (.escaped true)
  | .bracket, _ | .escaped true, _ => .more .bracket
  | .escaped false, _ => .more .body
  | _, 91 => .more .bracket
  | _, 92 => .more (.escaped false)
  | _, _ => .more .body

def Terminator (c : Nat) := c = 10 ∨ c = 13 ∨ c = 8232 ∨ c = 8233

instance (c : Nat) : Decidable (Terminator c) := by unfold Terminator;infer_instance

inductive End where
  | other
  | line (mode : Mode) (unit : Nat)
  | slash (rest : Text)
  deriving Repr, DecidableEq

def scan : Mode → Text → End
  | _,[] => .other
  | m,c :: cs =>
    if Terminator c then .line m c
    else match advance m c with
      | .comment => .other
      | .close => .slash cs
      | .more n => scan n cs

inductive Walk : Mode → Text → End → Prop
  | empty : Walk m [] .other
  | broken : Terminator c → Walk m (c :: cs) (.line m c)
  | comment : ¬Terminator c → advance m c = .comment → Walk m (c :: cs) .other
  | close : ¬Terminator c → advance m c = .close → Walk m (c :: cs) (.slash cs)
  | step : ¬Terminator c → advance m c = .more n → Walk n cs result → Walk m (c :: cs) result

theorem Walk.unique (ok : Walk m cs result) : scan m cs = result := by
  induction ok with
  | empty => rfl
  | broken t => rw [scan,ite_eq_left t]
  | comment t a | close t a => rw [scan,ite_eq_right t,a]
  | step t a _ ih => rw [scan,ite_eq_right t,a];exact ih

theorem walked (m : Mode) (cs : Text) : Walk m cs (scan m cs) := by
  induction cs generalizing m with
  | nil => exact .empty
  | cons c cs ih =>
    rw [scan]
    split
    next hit => exact .broken hit
    next other =>
      cases act : advance m c with
      | close => exact .close other act
      | comment => exact .comment other act
      | more next => exact .step other act (ih next)

theorem scan_iff : scan m cs = result ↔ Walk m cs result :=
  ⟨fun h => h ▸ walked m cs,Walk.unique⟩

theorem Walk.terminator (ok : Walk m cs (.line n c)) : Terminator c := by
  generalize eq : End.line n c = z at ok
  induction ok with
  | empty | comment | close => cases eq
  | broken found => cases eq;exact found
  | step _ _ _ ih => exact ih eq

theorem Walk.location (ok : Walk m cs (.line n c)) :
    ∃ before after, cs = before ++ c :: after := by
  generalize eq : End.line n c = z at ok
  induction ok with
  | empty | comment | close => cases eq
  | broken => cases eq;exact ⟨[],_,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨before,after,rfl⟩ := ih eq
    exact ⟨_ :: before,after,rfl⟩

theorem Walk.unclosed (ok : Walk m cs (.line n c)) (tail : Text) :
    ¬ Walk m cs (.slash tail) := by
  intro closed
  have conflict := ok.unique.symm.trans closed.unique
  cases conflict

theorem escaped_line (rest : Text) (bad : Terminator c) :
    Walk .body (92 :: c :: rest) (.line (.escaped false) c) ∧
    Walk .bracket (92 :: c :: rest) (.line (.escaped true) c) ∧
    Walk .first (c :: rest) (.line .first c) :=
  ⟨.step (by decide) rfl (.broken bad),.step (by decide) rfl (.broken bad),.broken bad⟩

theorem no_comments (xs : Text) :
    scan .first (47 :: xs) = .other ∧ scan .first (42 :: xs) = .other := ⟨rfl,rfl⟩

def scalar (x : Nat) := decide (x < 0xd800 ∨ (0xe000 ≤ x ∧ x < 0x10000))

def classify : Text → Option (Mode × Nat)
  | 47 :: body => do
    guard (body.all scalar)
    let .line n c := scan .first body | none
    return (n,c)
  | _ => none

def Rejected (s : Text) (m : Mode) (c : Nat) :=
  ∃ body, s = 47 :: body ∧ body.all scalar = true ∧ Walk .first body (.line m c) ∧
    Terminator c ∧ ∀ tail, ¬ Walk .first body (.slash tail)

theorem classified (ok : classify s = some (m,c)) : Rejected s m c := by
  unfold classify at ok
  split at ok
  next body =>
    cases valid : body.all scalar with
    | false => rw [valid] at ok;cases ok
    | true =>
      rw [valid] at ok
      cases ran : scan .first body <;> rw [ran] at ok <;> cases ok
      have trace := scan_iff.mp ran
      exact ⟨body,rfl,valid,trace,trace.terminator,trace.unclosed⟩
  next => cases ok

theorem classify_iff : classify s = some (m,c) ↔ Rejected s m c := by
  refine ⟨classified,?_⟩
  rintro ⟨body,rfl,valid,walk,_⟩
  rw [classify,valid,walk.unique]
  rfl

end JsProof.Objects.RegExpLine
