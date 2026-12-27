import Test262HeritageParse
import Test262HeritageRun

/-!
Full source proof for a closed sequence of derived constructor trials
and assertions. Unsupported inputs cannot satisfy an expected error.
Each instanceof test traverses the current heap independently.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

def accept (expect : Expect) (result : ResultOf ObjectId) : Option World :=
  match expect,result with
  | .normal name,(.ok id,next) => next.bind id name
  | .raises expected,(.error (.thrown actual),next) =>
    if expected = actual then some next else none
  | _,_ => none

inductive Accepted : Expect → ResultOf ObjectId → World → Prop
  | normal {next : World} {id : ObjectId} : next.bind id name = some final → Accepted (.normal name) (.ok id,next) final
  | raised : Accepted (.raises err) (.error (.thrown err),next) next

theorem accept_iff {expect result next} :
    accept expect result = some next ↔ Accepted expect result next := by
  constructor
  · intro ok
    obtain ⟨out,w⟩ := result
    cases expect with
    | normal name =>
      cases out with
      | ok => exact .normal ok
      | error => cases ok
    | raises expected =>
      cases out with
      | ok => cases ok
      | error fault =>
        cases fault with
        | unsupported => cases ok
        | thrown actual =>
          rw [accept] at ok
          split at ok
          · rename_i same; cases same; cases ok; exact .raised
          · cases ok
  · intro valid
    cases valid with
    | normal hit => exact hit
    | raised => simp only [accept,ite_true]

theorem never_unsupported (expected : Expect) (after : World) :
    accept expected (.error .unsupported,after) = none := by cases expected <;> rfl

def step (w : World) : Statement → Option World
  | .declare d => w.install d
  | .buffer name n => w.buffer name n
  | .construct req => (attempt w req.name req.arg).bind (accept req.expect)
  | .instanceOf name target result =>
    if checkInstance w name target = some result then some w else none

inductive Runs (w : World) : Statement → World → Prop
  | declare : w.install d = some next → Runs w (.declare d) next
  | buffer : w.buffer name n = some next → Runs w (.buffer name n) next
  | construct : attempt w req.name req.arg = some result → Accepted req.expect result next →
      Runs w (.construct req) next
  | instanceOf : checkInstance w name target = some result → Runs w (.instanceOf name target result) w

theorem step_iff {w stmt next} : step w stmt = some next ↔ Runs w stmt next := by
  constructor
  · intro ok
    cases stmt with
    | declare => exact .declare ok
    | buffer => exact .buffer ok
    | construct req =>
      rw [step] at ok
      cases made : attempt w req.name req.arg with
      | none => rw [made] at ok; cases ok
      | some result =>
        rw [made] at ok
        exact .construct made (accept_iff.mp ok)
    | instanceOf =>
      rw [step] at ok
      split at ok
      · rename_i observed; cases ok; exact .instanceOf observed
      · cases ok
  · intro run
    cases run with
    | declare ok => exact ok
    | buffer ok => exact ok
    | construct done valid =>
      rw [step,done]
      exact accept_iff.mpr valid
    | instanceOf ok => rw [step,ite_eq_left ok]

theorem Runs.instance_path {w name target positive next}
    (run : Runs w (.instanceOf name target positive) next) :
    next = w ∧ ∃ id cls proto,
      Classes.lookup name w.heap.extra.locals = some id ∧
      Classes.lookup target w.heap.extra.classes = some cls ∧
      fromConstructor w.heap cls.ctor = some proto ∧
      (positive = true ↔ Reach w.heap id proto) := by
  cases run with
  | instanceOf result => exact ⟨rfl,checked_path result⟩

theorem Runs.created {w name arg localVar next}
    (run : Runs w (.construct ⟨name,arg,.normal localVar⟩) next) :
    ∃ id, ∃ final : World, ∃ cls body input ready, bodyFor w name = some (cls,body) ∧
      evalArg w arg = some (input,ready) ∧ ready.heap.node id = none ∧
      Reach final.heap id cls.proto ∧ Reach final.heap id ready.root.proto ∧
      final.bind id localVar = some next := by
  cases run with
  | construct made valid =>
    cases valid with
    | normal bound =>
      obtain ⟨cls,body,input,ready,found,eval,_,_,fresh,derived,base⟩ := constructed made
      exact ⟨_,_,_,_,_,_,found,eval,fresh,derived,base,bound⟩

theorem Runs.caught {w name arg expected next}
    (run : Runs w (.construct ⟨name,arg,.raises expected⟩) next) :
    ∃ cls body input ready, bodyFor w name = some (cls,body) ∧
      evalArg w arg = some (input,ready) ∧ linked ready cls = true ∧
      Heritage.construct ready cls.ctor input body = (.error (.thrown expected),next) := by
  cases run with
  | construct made valid =>
    cases valid with
    | raised => exact attempted.mp made

/-- The unsupported constructor inputs in this profile cannot explain a caught error. -/
theorem describe_failure {base input reason}
    (hit : describe base input = some (.error reason)) :
    reason = .typeError ∧ (base = .symbol ∨ base = .bigint) := by
  cases base with
  | symbol => cases hit; exact ⟨rfl,.inl rfl⟩
  | bigint => cases hit; exact ⟨rfl,.inr rfl⟩
  | date =>
    cases input with
    | natural n => cases n <;> cases hit
    | _ => cases hit
  | _ => cases input <;> cases hit

theorem default_failure {w target args reason final}
    (hit : defaultCall w target args = (.error (.thrown reason),final)) :
    final = w ∧ reason = .typeError ∧ (w.base = .symbol ∨ w.base = .bigint) := by
  rw [defaultCall] at hit
  cases link : superId w target with
  | none => rw [link] at hit; cases hit
  | some fn =>
    rw [link] at hit
    change (if fn = w.root.ctor then native w fn args target
      else (.error .unsupported,w)) = _ at hit
    split at hit
    · rw [native] at hit
      split at hit
      · split at hit
        · cases hit
        · rename_i _ decoded
          cases hit
          exact ⟨rfl,describe_failure decoded⟩
        · split at hit <;> cases hit
      · cases hit
    · cases hit

def Cause (w : World) (body : Body) (arg : Input) : Failure → Prop
  | .reference => body = .empty ∨ body = .returns .undef
  | .typeError =>
    (∃ v, body = .returns v ∧ v ≠ .undef) ∨
    ((body.supplied arg).isSome = true ∧ (w.base = .symbol ∨ w.base = .bigint))

theorem construct_failure {w target arg body reason final}
    (hit : construct w target arg body = (.error (.thrown reason),final)) :
    final = w ∧ Cause w body arg reason := by
  cases body with
  | empty => cases hit; exact ⟨rfl,.inl rfl⟩
  | returns v =>
    by_cases undef : v = .undef
    · cases undef; cases hit; exact ⟨rfl,.inr rfl⟩
    · rw [primitive_return _ _ _ v undef] at hit
      cases hit
      exact ⟨rfl,.inl ⟨v,rfl,undef⟩⟩
  | default =>
    obtain ⟨same,eq,kind⟩ := default_failure hit
    cases eq
    exact ⟨same,.inr ⟨rfl,kind⟩⟩
  | superEmpty | forward =>
    rw [construct,forwarding] at hit
    obtain ⟨same,eq,kind⟩ := default_failure hit
    cases eq
    exact ⟨same,.inr ⟨rfl,kind⟩⟩

/-- The post-catch state is precisely the state after evaluating the argument.
    The callback cannot convert an unsupported operation into a passing throw. -/
theorem Runs.caught_reason {w name arg expected next}
    (run : Runs w (.construct ⟨name,arg,.raises expected⟩) next) :
    ∃ cls body input, bodyFor w name = some (cls,body) ∧
      evalArg w arg = some (input,next) ∧ linked next cls = true ∧
      Cause next body input expected := by
  obtain ⟨cls,body,input,ready,decl,args,check,hit⟩ := run.caught
  obtain ⟨same,why⟩ := construct_failure hit
  cases same
  exact ⟨_,_,_,decl,args,check,why⟩

def steps (w : World) : List Statement → Option World
  | [] => some w
  | stmt :: later => do
    let next ← step w stmt
    steps next later

inductive Completes : World → List Statement → World → Prop
  | done : Completes w [] w
  | next : Runs w stmt after → Completes after later final → Completes w (stmt :: later) final

theorem steps_iff {w statements final} :
    steps w statements = some final ↔ Completes w statements final := by
  induction statements generalizing w with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons stmt later ih =>
    constructor
    · intro ok
      cases ran : step w stmt with
      | none => rw [steps,ran] at ok; cases ok
      | some after =>
        rw [steps,ran] at ok
        exact .next (step_iff.mp ran) (ih.mp ok)
    · intro ok
      cases ok with
      | next ran tail =>
        rw [steps,step_iff.mpr ran]
        exact ih.mpr tail

theorem Completes.at_statement {w before stmt after final}
    (run : Completes w (before ++ stmt :: after) final) :
    ∃ previous next, Completes w before previous ∧ Runs previous stmt next ∧
      Completes next after final := by
  induction before generalizing w with
  | nil =>
    cases run with
    | next first tail => exact ⟨_,_,.done,first,tail⟩
  | cons first more ih =>
    rw [List.cons_append] at run
    cases run with
    | next hit tail =>
      obtain ⟨p,n,pre,observed,post⟩ := ih tail
      exact ⟨p,n,.next hit pre,observed,post⟩

def Program.check (p : Program) : Bool :=
  ((initial p).bind (fun w => steps w p.statements)).isSome

def Program.success (p : Program) : Prop :=
  ∃ w final, initial p = some w ∧ Completes w p.statements final

theorem Program.check_iff (p : Program) : p.check = true ↔ p.success := by
  unfold check
  constructor
  · intro ok
    cases ready : initial p with
    | none => rw [ready] at ok; cases ok
    | some w =>
      rw [ready] at ok
      change (steps w p.statements).isSome = true at ok
      cases done : steps w p.statements with
      | none => rw [done] at ok; cases ok
      | some final => exact ⟨_,_,ready,steps_iff.mp done⟩
  · rintro ⟨w,final,ready,done⟩
    rw [ready]
    change (steps w p.statements).isSome = true
    rw [steps_iff.mpr done]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    builtin p.parent = some p.builtin ∧ p.statements.any Statement.assertion = true ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,
    (parsed_family parsed).1,(parsed_family parsed).2,p.check_iff.mp ok⟩

end JsProof.Test262.Heritage
