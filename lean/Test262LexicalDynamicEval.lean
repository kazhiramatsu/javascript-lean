import Test262LexicalDynamicState

/-!
Direct eval inherits strictness. Indirect eval uses the global object even in a caller with an arguments binding. A successful declaration with no value is normalized to undefined before returning to the caller. Unsupported grammar is kept separate from the strict-mode early error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Objects
open GeneratorMeta (num unpack repack)

inductive Kind where
  | direct | indirect | constructor
  deriving Repr, DecidableEq, Lean.ToExpr

structure Body where
  directive : Bool
  statement : Statement
  deriving Repr, DecidableEq, Lean.ToExpr

def strictCode (kind : Kind) (caller : Bool) (b : Body) : Bool :=
  b.directive || (decide (kind = .direct) && caller)

def early (kind : Kind) (caller : Bool) (b : Body) : Bool :=
  strictCode kind caller b && Runtime.Dynamic.strictReserved b.statement.target.name

theorem early_iff (k caller b) : early k caller b = true ↔
    b.directive = true ∨ (k = .direct ∧ caller = true) := by
  rw [early,restricted,Bool.and_true,strictCode,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]

theorem independent {k} (ordinary : k ≠ Kind.direct) (b c d) :
    strictCode k c b = strictCode k d b := by
  cases k with
  | direct => exact False.elim (ordinary rfl)
  | indirect | constructor => rfl

theorem strict_declaration (s : Runtime.State) (x : Restricted) :
    ¬ Runtime.Dynamic.Admissible s true (.variable x.name) :=
  (Runtime.Dynamic.violates_iff ..).mp (restricted x)

def place (b : Body) : ScopeEval.Place :=
  ScopeEval.instantiate false [[]] b.statement.target.name

theorem no_intervening (b : Body) :
    place b = .caller ∧ ScopeEval.Instantiated false [[]] b.statement.target.name .caller :=
  ⟨rfl,ScopeEval.instantiated ..⟩

def step (deletable : Bool) (a : Statement) (s : Frame) :
    Option (Option Objects.Value × Frame) := do
  match a with
  | .bare name => pure (none, ← bindVar s name deletable)
  | .assign name n => pure (some (num n), ← setValue s name (num n))

inductive Step (deletable : Bool) (s : Frame) :
    Statement → Option Objects.Value → Frame → Prop where
  | bare : bindVar s x deletable = some t → Step deletable s (.bare x) none t
  | write : setValue s x (num n) = some t → Step deletable s (.assign x n) (some (num n)) t

theorem step_iff {d a s x t} : step d a s = some (x,t) ↔ Step d s a x t := by
  constructor
  · intro h
    cases a with
    | bare =>
      obtain ⟨_,bound,h⟩ := unpack h
      cases h
      exact .bare bound
    | assign =>
      obtain ⟨_,put,h⟩ := unpack h
      cases h
      exact .write put
  · intro h
    cases h with
    | bare e | write e => exact repack e rfl

inductive Answer where
  | syntaxError
  | normal (value : Objects.Value)
  deriving Repr, DecidableEq

def perform (direct caller : Bool) (b : Body) (s : Frame) : Option (Answer × Frame) := do
  if early (if direct then .direct else .indirect) caller b then
    pure (.syntaxError,s)
  else
    guard (place b = .caller)
    let (v,t) ← step true b.statement (if direct then s else {s with arguments := none})
    pure (.normal (v.getD .undef),if direct then t else {s with global := t.global})

def Performed (direct caller : Bool) (b : Body) (s : Frame) (a : Answer) (t : Frame) : Prop :=
  let k := if direct then Kind.direct else Kind.indirect
  (early k caller b = true ∧ a = .syntaxError ∧ t = s) ∨
  (early k caller b = false ∧
    ScopeEval.Instantiated false [[]] b.statement.target.name .caller ∧
    ∃ v u, Step true (if direct then s else {s with arguments := none}) b.statement v u ∧
      a = .normal (v.getD .undef) ∧ t = (if direct then u else {s with global := u.global}))

theorem perform_iff {direct caller b s a t} :
    perform direct caller b s = some (a,t) ↔ Performed direct caller b s a t := by
  rw [perform]
  unfold Performed
  dsimp only
  by_cases bad : early (if direct then .direct else .indirect) caller b = true
  · rw [ite_eq_left bad]
    constructor
    · intro ok
      cases ok
      exact .inl ⟨bad,rfl,rfl⟩
    · rintro (⟨_,rfl,rfl⟩|⟨no,_⟩)
      · rfl
      · cases bad.symm.trans no
  · have clean := bad
    rw [ite_eq_right clean]
    constructor
    · intro ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨⟨v,u⟩,ran,ok⟩ := unpack ok
      cases ok
      exact .inr ⟨Bool.eq_false_iff.mpr clean,(no_intervening b).2,
        v,u,step_iff.mp ran,rfl,rfl⟩
    · rintro (⟨bad,_⟩|⟨_,_,v,u,run,rfl,rfl⟩)
      · exact False.elim (clean bad)
      · exact repack (x := ()) rfl (repack (step_iff.mpr run) rfl)

theorem rejected (k caller b s)
    (bad : b.directive = true ∨ (k = true ∧ caller = true)) :
    perform k caller b s = some (.syntaxError,s) := by
  apply perform_iff.mpr
  refine .inl ⟨(early_iff ..).mpr ?_,rfl,rfl⟩
  rcases bad with decl|⟨rfl,h⟩
  · exact .inl decl
  · exact .inr ⟨rfl,h⟩

theorem direct_arguments (g : Object) (v) :
    perform true false ⟨false,.bare .arguments⟩ ⟨g,some v⟩ =
      some (.normal .undef,⟨g,some v⟩) := rfl

theorem indirect_arguments (caller : Bool) (a n) :
    perform false caller ⟨false,.assign .arguments n⟩ ⟨freshRealm,a⟩ =
      some (.normal (num n),⟨freshRealm.put (GeneratorMeta.key "arguments") (.fresh (num n)),a⟩) :=
  rfl

end JsProof.Test262.LexicalDynamic
