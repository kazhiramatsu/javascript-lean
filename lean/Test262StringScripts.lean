import Test262StringCoercion

/-! A catalogue supplies a typed intrinsic, its §18 table entry and
the plan for its algorithm. An assertion observes either SameValue,
an intrinsic TypeError, or the constructor of an exception object in
the final heap. The next statement sees that heap even after a throw. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.StringScripts
open Objects
open Values (Datum Text)
open PrimitiveHome (key)

structure Library (M : Type) where
  resolve : String → Option M
  name : M → String
  arity : M → Nat
  plan : M → Objects.Value → List Objects.Value → Strings.Plan
  ops : Strings.Ops State := operations

def Library.Specified (lib : Library M) : Prop :=
  ∀ m, Properties.Method.mk ["String","prototype"] (lib.name m) (lib.name m) (lib.arity m) ∈
    Properties.standard "String"

inductive Expected where
  | same (value : Datum)
  | sameName (name : String)
  | typeError
  | harness
  deriving Repr, Lean.ToExpr

def Expected.test (out : Strings.Trace State) : Expected → Bool
  | .same want => match out.result with
    | .normal v => Harness.same v want
    | _ => false
  -- Evaluate the second argument of assert.sameValue after the call.
  -- Receiver and argument conversion may have changed the binding.
  | .sameName name => match out.result, out.heap.extra.read name with
    | .normal v, some (.primitive want) => Harness.same v want
    | _, _ => false
  | .typeError => decide (out.result = .typeError)
  | .harness => match out.result with
    | .throwValue (.object i) =>
      match lookup out.heap i (key "constructor") with
      | some (.normal (.object j),_) => decide (j = 5)
      | _ => false
    | _ => false

inductive Observed (out : Strings.Trace State) : Expected → Prop where
  | same : out.result = .normal d → Observed out (.same d)
  | sameName : out.result = .normal d →
      out.heap.extra.read name = some (.primitive d) → Observed out (.sameName name)
  | typeError : out.result = .typeError → Observed out .typeError
  | harness : out.result = .throwValue (.object i) →
      Get getter out.heap i (key "constructor") (.object i) 3 (.normal (.object 5),t) →
      Observed out .harness

theorem observed (ok : Expected.test out expected = true) : Observed out expected := by
  cases expected with
  | same v =>
    rw [Expected.test] at ok
    split at ok
    next hit => exact .same (hit.trans (congrArg Completion.normal ((Harness.same_iff _ _).mp ok)))
    next => cases ok
  | sameName name =>
    rw [Expected.test] at ok
    split at ok
    next v d returned read =>
      exact .sameName (returned.trans (congrArg Completion.normal ((Harness.same_iff _ _).mp ok))) read
    next => cases ok
  | typeError => exact .typeError (of_decide_eq_true ok)
  | harness =>
    rw [Expected.test] at ok
    split at ok
    next i hit =>
      split at ok
      next j t seen =>
        have eq : j = 5 := of_decide_eq_true ok
        cases eq
        exact .harness hit (lookup_iff.mp seen)
      next => cases ok
    next => cases ok

inductive Statement where
  | bind (name : String) (writable : Bool) (x : Argument)
  | capture (localName name : String)
  | typeOf (name : String) (expected : Text)
  | read (name : String) (expected : Datum)
  | invoke (method : String) (explicitThis : Bool)
      (target : Argument) (args : List Argument) (expected : Expected)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def define (name : String) (writable : Bool) (x : Argument) (h : World) : Option World := do
  let (v,t) ← evaluate x h
  guard (t.extra.binding name).isNone
  let count := writable && decide (v = .primitive (.number .posZero))
  return {t with extra.locals := ⟨name,v,count⟩ :: t.extra.locals}

def direct (h : World) : Objects.Value → Bool
  | .primitive (.text _) => true
  | .object i => h.extra.wrappers.any (fun p => p.1 == i &&
      match p.2 with | .primitive (.text _) => true | _ => false)
  | _ => false

def Library.method (lib : Library M) (name : String) :=
  (lib.resolve name).filter (fun m => decide (lib.name m = name))

def step (lib : Library M) (h : World) : Statement → Option World
  | .bind localName writable x => define localName writable x h
  | .capture _ name => (lib.method name).map (fun _ => h)
  | .typeOf name expected => do
    let _ ← lib.method name
    if expected = Assignments.ascii "function" then return h else none
  | .read localName d => do
    let .primitive v ← h.extra.read localName | none
    if Harness.same v d then return h else none
  | .invoke name explicitThis target args expected => do
    let (r,t) ← evaluate target h
    let m ← lib.method name
    if explicitThis || direct t r then
      let (vs,u) ← arguments args t
      let out ← (lib.plan m r vs).run lib.ops u
      if expected.test out then return out.heap else none
    else none

inductive Step (lib : Library M) (h : World) : Statement → World → Prop where
  | bind : define localName writable x h = some t → Step lib h (.bind localName writable x) t
  | capture : lib.method name = some m → Step lib h (.capture localName name) h
  | typeOf : lib.method name = some m →
      Step lib h (.typeOf name (Assignments.ascii "function")) h
  | read : h.extra.read localName = some (.primitive d) → Step lib h (.read localName d) h
  | invoke : evaluate target h = some (r,t) → lib.method name = some m →
      (explicitThis || direct t r) = true → Arguments args t vs u →
      Strings.Executes lib.ops u (lib.plan m r vs) out →
      Strings.Effects lib.ops u out.events out.result out.heap →
      Observed out expected → Step lib h (.invoke name explicitThis target args expected) out.heap

theorem step_sound (ok : step lib h s = some t) : Step lib h s t := by
  cases s with
  | bind => exact .bind ok
  | capture =>
    obtain ⟨_,hit,rfl⟩ := Assign.map_some ok
    exact .capture hit
  | typeOf =>
    obtain ⟨m,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => cases yes;cases rest;exact .typeOf hit
    next => cases rest
  | read =>
    obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next =>
      split at rest
      next yes => cases (Harness.same_iff _ _).mp yes;cases rest;exact .read hit
      next => cases rest
    next => cases rest
  | invoke =>
    obtain ⟨⟨r,u⟩,recv,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,hit,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next yes =>
      obtain ⟨⟨vs,v⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨out,run,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next same =>
        cases rest
        have exec := Strings.run_iff.mp run
        exact .invoke recv hit yes (arguments_iff.mp args) exec (Strings.effects exec) (observed same)
      next => cases rest
    next => cases rest

def run (lib : Library M) (h : World) : Program → Option World
  | [] => some h
  | s :: ss => (step lib h s).bind (fun t => run lib t ss)

inductive Runs (lib : Library M) : World → Program → World → Prop where
  | nil : Runs lib h [] h
  | cons : Step lib h s t → Runs lib t ss u → Runs lib h (s :: ss) u

theorem runs (ok : run lib h p = some t) : Runs lib h p t := by
  induction p generalizing h with
  | nil => cases ok;exact .nil
  | cons s ss ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step_sound hit) (ih rest)

def calls (p : Program) := p.any (fun s => match s with | .invoke .. => true | _ => false)
def check (lib : Library M) (p : Program) := calls p && (run lib initial p).isSome
def Verified (lib : Library M) (p : Program) :=
  lib.Specified ∧ calls p = true ∧ ∃ final, Runs lib initial p final

theorem verified (spec : lib.Specified) (ok : check lib p = true) : Verified lib p := by
  obtain ⟨called,done⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨spec,called,?_⟩
  cases hit : run lib initial p with
  | none => rw [hit] at done;cases done
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringScripts
