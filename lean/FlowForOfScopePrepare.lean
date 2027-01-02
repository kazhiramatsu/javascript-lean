import FlowForOfScopeAction

/-!
Capture the pre-loop closure at the specified declaration point. The
array expressions run in order in the head environment. The admitted
direct eval has only a var write to the shared outer cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}
open ForOf.Lexical (Table Totals)
open ForOf.Lexical (Action EmptyResult)
open ForOf.Lexical (Experiment Pattern Probe Statement Expr Site Timing)


abbrev World := ForOf.Lexical.State

def save (site : Site) (env : Environment) (body : Body := .returning) : Code World Unit :=
  .read fun s => .write (s.capture site env body) (.done ())

def writeOuter (x : Atom) : Code World Unit :=
  .read fun s => (isolate s.memory (write x)).bind fun result =>
    .write {s with memory := result.2} (.done ())

def initial (timing : Timing) : World :=
  {memory := {outside := match timing with
    | .beforeVar => .initialized .undef
    | _ => .tdz}}

def setup (p : Experiment) : Code World Unit :=
  match p.before with
  | .absent => writeOuter p.outside
  | .beforeLet | .beforeVar => (save .before globals).bind fun _ => writeOuter p.outside
  | .afterLet => (writeOuter p.outside).bind fun _ => save .before globals

def prepare (p : Experiment) : Code World Unit :=
  (setup p).bind fun _ => if p.expression then
    save .expr (temporary globals p.pattern.binds) .probeType
  else .done ()

theorem prepare_eq (p : Experiment) :
    effect (prepare p) (initial p.before) = some ((),ForOf.Lexical.prepare p) := by
  obtain ⟨outside,before,pattern,expr,iteration,checks⟩ := p
  cases before <;> cases expr <;> rfl

def evaluate (env : Environment) : ForOf.Lexical.Expr → Code World Atom
  | .constant v => .done v
  | .capture code => (save .expr env code).bind fun _ => .done (.object 0)
  | .evalVar v => (writeOuter v).bind fun _ => .done .undef

theorem evaluate_eq (env : Environment) (e : ForOf.Lexical.Expr) (s : World) :
    effect (evaluate env e) s = some (ForOf.Lexical.evaluate env s e) := by
  cases e <;> rfl

theorem row_eq (env : Environment) (es : List ForOf.Lexical.Expr) (s : World) :
    effect (Flow.Events.compile (evaluate env) es) s = some (ForOf.Lexical.row env s es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [Flow.Events.compile,sequence,evaluate_eq,ForOf.Lexical.row]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,ih]
    rfl

def makeFrame (pat : Pattern) (values : List Atom) : Code World Environment :=
  .read fun s => if pat.binds then
    (isolate s.memory (enter globals false (ForOf.Lexical.atValue values 0))).bind fun pair =>
      .write {s with memory := pair.2} (.done pair.1)
  else .done (none::globals)

theorem makeFrame_eq (pat : Pattern) (values : List Atom) (s : World) :
    effect (makeFrame pat values) s =
      some (ForOf.Lexical.enter s pat.binds (ForOf.Lexical.atValue values 0)) := by
  rw [makeFrame,effect,ForOf.Lexical.enter]
  cases pat.binds <;> rfl

def bindPattern (pat : Pattern) (values : List Atom) : Code World Environment :=
  (makeFrame pat values).bind fun frame =>
    if ForOf.Lexical.atValue values pat.defaultIndex = .undef then
      (save .decl frame).bind fun _ => .done frame
    else .done frame

theorem bind_eq (pat : Pattern) (values : List Atom) (s : World) :
    effect (bindPattern pat values) s = some (ForOf.Lexical.initializePattern s pat values) := by
  rw [bindPattern,sequence,makeFrame_eq,ForOf.Lexical.initializePattern]
  dsimp only [Bind.bind,Option.bind]
  by_cases absent : ForOf.Lexical.atValue values pat.defaultIndex = .undef
  · rw [ite_eq_left absent,ite_eq_left absent];rfl
  · rw [ite_eq_right absent,ite_eq_right absent];rfl

end JsProof.Test262.ForOfScopeComposition
