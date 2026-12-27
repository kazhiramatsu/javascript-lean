import Test262ClassPrivateEvalSyntax

/-!
EvalDeclarationInstantiation validates private identifiers against
the complete chain of the eval's private environment before running the
first statement. Each admitted Script has exactly one private use. The
marker is the first statement if present. An unresolved private name
therefore leaves it unchanged.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

def Code.valid (code : Code) (env : Fresh.Env) : Bool :=
  env.any (fun s => PrivateScope.declares s.entries code.label)

theorem Code.resolves {code : Code} {env : Fresh.Env} :
    code.valid env = true ↔ ∃ binding, PrivateScope.Resolves code.label env binding := by
  induction env with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h
  | cons level outer ih =>
    cases decl : PrivateScope.declares level.entries code.label with
    | true =>
      constructor
      · intro _; exact ⟨_,.here decl⟩
      · intro _
        rw [valid,List.any_cons,decl]
        rfl
    | false =>
      rw [valid,List.any_cons,decl,Bool.false_or]
      constructor
      · intro ok
        obtain ⟨b,found⟩ := ih.mp ok
        exact ⟨b,.outside decl found⟩
      · rintro ⟨b,found⟩
        apply ih.mpr
        exact ⟨b,(PrivateScope.inherited_name level outer decl).mp found⟩

inductive Entry where
  | rejected (flag : Bool)
  | execute (flag : Bool)
  deriving Repr, DecidableEq

def Code.instantiate (c : Code) (env : Fresh.Env) (flag : Bool) : Entry :=
  if c.valid env then .execute (c.marker.isSome || flag) else .rejected flag

theorem Code.rejects_iff {c : Code} {env flag observed} :
    c.instantiate env flag = .rejected observed ↔
      (¬∃ binding, PrivateScope.Resolves c.label env binding) ∧ observed = flag := by
  rw [instantiate,← resolves]
  split
  · rename_i valid
    constructor
    · intro h; cases h
    · intro h; exact False.elim (h.1 valid)
  · rename_i invalid
    constructor
    · intro eq; cases eq; exact ⟨invalid,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

theorem Code.entered {c : Code} {env flag observed}
    (ok : c.instantiate env flag = .execute observed) :
    (∃ b, PrivateScope.Resolves c.label env b) ∧ observed = (c.marker.isSome || flag) := by
  rw [instantiate] at ok
  split at ok
  · rename_i valid
    cases ok
    exact ⟨resolves.mp valid,rfl⟩
  · cases ok

-- A single lexical scope is enough for the probes. Its identity is
-- local to the probe. Only the spellings are observed at this stage.
def scope (binding : Option String) : PrivateScope.Scope :=
  ⟨0,binding.toList.map (fun label => ⟨false,label,.hidden (.field .undef)⟩)⟩

def Host.env : Host → Fresh.Env
  | .classBody _ _ .outside => []
  | .classBody _ binding _ => [scope binding]
  | _ => []

theorem later_decl (classId binding member child) :
    (Host.classBody classId binding (.method member (some child))).env =
      (Host.classBody classId binding (.method member none)).env := rfl

theorem outside_class (classId binding) (c : Code) (flag : Bool) :
    c.instantiate (Host.classBody classId binding .outside).env flag = .rejected flag := rfl

def Early.run (e : Early) : Option (List Event) :=
  match e.code.instantiate e.host.env false with
  | .execute _ => none
  | .rejected flag =>
    if flag = e.expect then some [.caught .syntax,.same (.flag flag) (.flag e.expect)]
    else none

def Early.Passed (e : Early) (events : List Event) : Prop :=
  (¬∃ b, PrivateScope.Resolves e.code.label e.host.env b) ∧ e.expect = false ∧
    events = [.caught .syntax,.same (.flag false) (.flag false)]

theorem Early.passed {e : Early} {events} (ok : e.run = some events) : e.Passed events := by
  rw [run] at ok
  cases init : e.code.instantiate e.host.env false with
  | execute _ => rw [init] at ok; cases ok
  | rejected flag =>
    rw [init] at ok
    change (if flag = e.expect then some [Event.caught .syntax,.same (.flag flag) (.flag e.expect)]
      else none) = some events at ok
    obtain ⟨absent,unchanged⟩ := Code.rejects_iff.mp init
    split at ok
    · rename_i yes
      cases ok
      rw [Passed,← yes,unchanged]
      exact ⟨absent,rfl,rfl⟩
    · cases ok
end JsProof.Test262.Classes.PrivateEval
