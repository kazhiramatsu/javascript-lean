import Test262SmClassEvalLinks

/-!
Each successful anonymous class falls through with the bound object. The other branch requires an actual early read, then the same fresh ReferenceError entering the catch handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


structure Global where
  env : Env
  errors : World
  last : V

def start : Global := ⟨intrinsic,HarnessSelf.initial,.undef⟩

def lookup : Leaf → Bool
  | .read | .typeofThis => true
  | _ => false

def caught (s : Global) (name : Option String) : Global :=
  ⟨(create s.env name s.errors).frame.env,next .reference s.errors,.undef⟩

def conclude (t : Activation) (i : Nat) : Global :=
  ⟨t.frame.env,t.errors,.object i⟩

def step (s : Global) : Entry → Option Global
  | .success body => do
    let t ← run (create s.env none s.errors) body
    let i ← t.frame.self
    pure (conclude t i)
  | .unbound name e => do
    let l ← focus 16 e
    guard (lookup l)
    pure (caught s name)

def Raised (s : Global) (name : Option String) (e : Expr) :=
  let a := create s.env name s.errors
  evaluate 16 e a = some (.thrown (.object s.errors.nodes.length),
    ⟨a.frame.note .readThis,next .reference s.errors⟩)

theorem raised {s name e l} (path : Path 16 e l) (read : lookup l = true) :
    Raised s name e := by
  simp only [Raised,path.equivalent]
  cases l <;> first | rfl | cases read

inductive Step (s : Global) : Entry → Global → Prop where
  | normal : Commands (create s.env none s.errors) body t → t.frame.self = some i →
    Classes.Derived.finish t.frame.self .normal = .object i →
    Step s (.success body) (conclude t i)
  | reference : Path 16 e l → lookup l = true → Raised s name e →
    Checked .reference s.errors (caught s name).errors →
    Step s (.unbound name e) (caught s name)

theorem step_iff {s e t} (ready : Ready s.errors) : step s e = some t ↔ Step s e t := by
  constructor
  · intro ok
    cases e with
    | success body =>
      obtain ⟨after,ran,hit⟩ := unpack ok
      obtain ⟨i,read,equal⟩ := unpack hit
      cases equal
      exact .normal (run_iff.mp ran) read (by rw [read];rfl)
    | unbound name e =>
      obtain ⟨l,read,hit⟩ := unpack ok
      obtain ⟨_,test,equal⟩ := unpack hit
      have path := focus_iff.mp read
      have yes := ScopeEval.allowed test
      cases equal
      exact .reference path yes (raised path yes) (ready.checked .reference)
  · intro ok
    cases ok with
    | normal ran read _ => exact repack (run_iff.mpr ran) (repack read rfl)
    | reference path yes _ _ =>
      refine repack (focus_iff.mpr path) (repack (x:=()) ?_ rfl)
      rw [yes];rfl

theorem Step.ready {s e t} (ok : Step s e t) (r : Ready s.errors) : Ready t.errors := by
  cases ok with
  | normal run _ _ => unfold conclude; dsimp;rw [run.preserved];exact r
  | reference => exact r.after .reference

theorem Step.result {s body t} (ok : Step s (.success body) t) :
    let a := create s.env none s.errors
    t.last = .object a.frame.env.h.nodes.length ∧ t.errors = s.errors ∧
    t.env.h.node a.frame.env.h.nodes.length = some (instanceObj a) ∧
    ∀ i o, a.frame.env.h.node i = some o → t.env.h.node i = some o := by
  cases ok with
  | normal run read _ =>
    have fresh := run.fresh rfl read
    refine ⟨congrArg Value.object fresh.1,run.preserved,?_,?_⟩
    · simp only [conclude,fresh.2]
      exact Heap.node_allocate _ _
    · intro i o hit
      simp only [conclude,fresh.2]
      exact Heap.allocate_preserves hit _

theorem Step.caught {s name e t} (ok : Step s (.unbound name e) t) :
    Raised s name e ∧ t.last = .undef ∧ Checked .reference s.errors t.errors ∧
    t.env = (create s.env name s.errors).frame.env := by
  cases ok with
  | reference _ _ err checked => exact ⟨err,rfl,checked,rfl⟩

end JsProof.Test262.SmClassEval
