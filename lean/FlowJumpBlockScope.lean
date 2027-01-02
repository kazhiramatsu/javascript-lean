import FlowJumpBlockCells

/-!
Creating the block function and publishing an Annex B binding are
separate actions. A control transfer skips the latter but still removes
the temporary lexical slot. Neither exception nor return escapes cleanup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open JumpGroup (Atom successor)
open JumpBlock (Store Scope Home Alias Form Nested Numbers Act instantiate extra
  initial projected innerName outerName)
variable {s t : Store} {x y : CodeBlock} {a b : Act} {r : TryFlow.Result Atom}
  {p : JumpBlock.Program} {f : Form} {enabled : Bool} {v : Nat} {k : Key}

def declaration : CodeBlock :=
  .read fun s =>
    fetch s.scope.lexical fun id =>
      require (id = JumpBlock.innerId)
        (let legacy := match s.scope.legacy with
          | .absent => Alias.absent
          | _ => .installed
         .write {s with scope := {s.scope with legacy, reached := true}} (.done (.normal none)))

theorem declaration_eq : Implements declaration JumpBlock.declaration := by
  intro s
  rw [declaration,effect,Flow.Linear.lookup,JumpBlock.declaration,Scope.evaluate]
  cases slot : s.scope.lexical with
  | none => rfl
  | some id =>
    dsimp only [Bind.bind,Option.bind]
    rw [require_eq,slot]
    cases s.scope.legacy <;> cases (guard (id = JumpBlock.innerId) : Option Unit) <;> rfl

def around (body : CodeBlock) : CodeBlock :=
  .read fun s => .write {s with scope := s.scope.enter} <|
    body.bind fun exit => .read fun t =>
      .write {t with scope := t.scope.leave} (.done exit)

theorem around_eq (h : Implements x a) : Implements (around x) (JumpBlock.around a) := by
  intro s
  rw [around,effect,effect,sequence,h,JumpBlock.around]
  apply continue_eq
  rintro ⟨r,t⟩; rfl

theorem around_iff :
    Trace (around x) s r t ↔
      ∃ u, Trace x {s with scope := s.scope.enter} r u ∧ t = {u with scope := u.scope.leave} := by
  rw [Trace,trace_iff,around,effect,effect]
  rw [← trace_iff,← Trace]
  rw [bind_iff]
  constructor
  · rintro ⟨exit,u,hit,last⟩
    rw [Trace,trace_iff] at last
    change some (exit,{u with scope := u.scope.leave}) = some (r,t) at last
    cases last; exact ⟨_,hit,rfl⟩
  · rintro ⟨u,path,rfl⟩
    exact ⟨_,_,path,trace_iff.mpr rfl⟩

theorem skipped (hit : Trace x {s with scope := s.scope.enter} r t)
    (abrupt : r.normalExit = false) :
    Trace (around (follow x declaration)) s r {t with scope := t.scope.leave} :=
  around_iff.mpr ⟨t,TryFlowComposition.bypass hit abrupt,rfl⟩

def label (name : String) (x : CodeBlock) := JumpRoute.label name (fun _ => x) []
def doZero (name : String) (x : CodeBlock) :=
  JumpRoute.label name (JumpRoute.constant false x 2 false .undef) []

theorem label_eq (ok : Implements x a) (name) :
    Implements (label name x) (JumpBlock.label name a) :=
  JumpRoute.label_eq (item := fun _ => x) (orig := fun _ => a) (fun _ => ok) name []

theorem do_eq (ok : Implements x a) (name) :
    Implements (doZero name x) (JumpBlock.doZero name a) :=
  JumpRoute.label_run ok false 2 false .undef name []

theorem do_iff {name} : Trace (doZero name x) s r t ↔
    ∃ exit, (∃ n, n ≤ 2 ∧ TryLoopComposition.Execution
      (JumpRoute.simple false x [name]) n false .undef s (exit,t)) ∧
      TryFlow.ClosedLabel name exit r := by
  rw [doZero,JumpRoute.label_iff]
  exact exists_congr fun _ => and_congr TryLoopComposition.pump_iff Iff.rfl

end JsProof.Test262.JumpBlockComposition
