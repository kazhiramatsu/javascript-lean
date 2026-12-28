import Test262RegExpArgumentsFrame

/-! Resolve replacement and dispatch either ordinary matching or an
empty-array result from a user override. A successful observation
requires the assigned object, read through its original binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArguments
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpClosures (write localVar)
open RegExpCallback (prepare Prepared prepared Context overrideAt Overridden overridden
  empty invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)

structure Program where
  name : String
  pattern : RegExpSyntax.Literal
  overrideExec : Bool
  subject : Text
  wants : List (Key × Datum)
  deriving Lean.ToExpr

def setup (p : Program) : Option (Context × World) := do
  let (c,h) ← prepare (.inline p.pattern)
  if p.overrideExec then overrideAt c h empty
  else return (c,h)

def Ready (p : Program) (c : Context) (h : World) :=
  ∃ src t, Prepared (.inline p.pattern) src t ∧
   (if p.overrideExec then Overridden src t empty c h else c = src ∧ h = t)

theorem ready (ok : setup p = some (c,h)) : Ready p c h := by
  rw [setup] at ok
  obtain ⟨⟨src,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨src,t,prepared made,?_⟩
  dsimp only at rest
  split at rest
  next yes => rw [ite_eq_left yes]; exact overridden rest
  next no => rw [ite_eq_right no]; cases rest; exact ⟨rfl,rfl⟩

theorem every {xs : List α} {f : α → Bool} (ok : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro x mem;cases mem
  | cons a rest ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x mem
    cases mem with
    | head => exact yes
    | tail _ hit => exact ih tail _ hit

def observe (p : Program) (h : World) :=
  match localVar h p.name with
  | some (.object i) => p.wants.all (fun (k,d) => read h i k d)
  | _ => false

def Observed (p : Program) (h : World) :=
  ∃ i, localVar h p.name = some (.object i) ∧ Objects.Value.object i ≠ .undef ∧
    ∀ pair ∈ p.wants, Saw h i pair.1 pair.2

theorem observed (ok : observe p h = true) : Observed p h := by
  unfold observe at ok
  split at ok
  next i hit =>
    refine ⟨i,hit,?_⟩
    constructor
    · intro eq; cases eq
    intro pair member
    exact saw (every ok pair member)
  next => cases ok

def initial (p : Program) (h : World) := write h p.name .undef

def check (p : Program) : Bool :=
  match setup p with
  | some (c,h) =>
    match invoke c (capture p.name) (initial p h) p.subject with
    | some (.normal _,t) => observe p t
    | _ => false
  | none => false

def Verified (p : Program) :=
  ∃ c h v t, Ready p c h ∧
    Invoked c (capture p.name) (initial p h) p.subject (.normal v,t) ∧ Observed p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next c h pre =>
    split at ok
    next v t hit => exact ⟨c,h,v,t,ready pre,invoked hit,observed ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpArguments
