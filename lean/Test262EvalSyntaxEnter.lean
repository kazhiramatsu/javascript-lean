import Test262EvalSyntaxReason
import Test262TryLoopTrace

/-!
Pre-instantiate the outer Script. A declaration in the nested loops places i and j on the ordinary global. In assert.throws callbacks the counter belongs to the callback alone. The chosen projection of f preserves its identity, callable role and exact body text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

inductive Shell where
  | guardIf | nested | named | target | helper | localLoop
  deriving DecidableEq, Lean.ToExpr

def Shell.context : Shell → Context
  | .nested => {iteration := true}
  | .named | .helper => {functionBody := true}
  | .localLoop => {iteration := true,functionBody := true}
  | _ => {}

def Shell.throwsCheck : Shell → Bool
  | .helper | .localLoop => true
  | _ => false

structure Task where
  site : Shell
  direct : Bool
  text : Text
  deriving Lean.ToExpr

structure Program where
  x : Bool
  tasks : List Task
  deriving Lean.ToExpr

structure State where
  global : Object := {}
  world : World := realm
  routine : Option (Nat × Text) := none
  localI : V := .undef

def State.set (s : State) (name : String) (v : V) :=
  {s with global := s.global.put (key name) (.data v true true false)}

def State.reserve (s : State) (task : Task) : State :=
  match task.site with
  | .named =>
    let (id,h) := s.world.fresh .ordinary {properties := GeneratorMeta.metadata "f" 0}
    {(s.set "f" (.object id)) with routine := some (id,task.text),world := h}
  | .target => s.set "value" .undef
  | .nested => (s.set "i" .undef).set "j" .undef
  | _ => s

def Program.start (p : Program) :=
  let s : State := if p.x then ({} : State).set "x" .undef else {}
  p.tasks.foldl State.reserve s

def callable (s : State) (text : Text) : Bool :=
  match s.routine with
  | none => false
  | some (id,body) => decide (s.global.own (key "f") = some (.data (.object id) true true false)) &&
      (s.world.role id).callable && decide (body = text)

def available (s : State) (p : Task) :=
  if p.site = .named then callable s p.text else true

theorem declared (s : State) (direct text) :
    callable (s.reserve ⟨.named,direct,text⟩) text = true := by
  change decide (((s.set "f" _).global.own (key "f")) = _) && _ && _ = true
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (Objects.Object.own_put ..),?_⟩,(show decide (text = text) = true from decide_eq_true rfl)⟩
  simp only [State.reserve,World.fresh,World.mark,World.role,GeneratorMeta.slot,Objects.Heap.allocate]
  rw [ite_true]
  rfl

inductive Counter where
  | outer | inner | localIndex

def Counter.write (index : Counter) (s : State) (n : Nat) :=
  match index with
  | .outer => s.set "i" (num n)
  | .inner => s.set "j" (num n)
  | .localIndex => {s with localI := num n}

def Counter.read : Counter → State → Option V
  | .localIndex,s => some s.localI
  | .outer,s => do
    let some (.data v _ _ _) := s.global.own (key "i") | none
    pure v
  | .inner,s => do
    let some (.data v _ _ _) := s.global.own (key "j") | none
    pure v

theorem wrote (k : Counter) (s : State) (n : Nat) : k.read (k.write s n) = some (num n) := by
  cases k with
  | localIndex => rfl
  | outer | inner => simp only [Counter.read,Counter.write,State.set,Objects.Object.own_put]; rfl

def Counter.test (k : Counter) (s : State) : Option Bool := do
  let .primitive (.number n) ← k.read s | none
  pure ((Values.Number.ofNat 1).ge n)

def Counter.advance (k : Counter) (s : State) : Option State := do
  let v ← k.read s
  guard (v = num 0)
  pure (k.write s 1)

theorem entered (k : Counter) (s : State) :
    k.test (k.write s 0) = some true ∧
    k.advance (k.write s 0) = some (k.write (k.write s 0) 1) := by
  rw [Counter.test,Counter.advance,wrote]
  exact ⟨rfl,rfl⟩

def Shell.before (site : Shell) (s : State) : State :=
  match site with
  | .nested => Counter.inner.write (Counter.outer.write s 0) 0
  | .localLoop => Counter.localIndex.write s 0
  | _ => s

theorem initialLoop (s : State) :
    (Shell.nested.before s).global.own (key "i") = some (.data (num 0) true true false) ∧
    (Shell.nested.before s).global.own (key "j") = some (.data (num 0) true true false) := by
  simp only [Shell.before,Counter.write,State.set]
  exact ⟨(Objects.Object.own_put_other _ (by decide : key "i" ≠ key "j") _).trans
    (Objects.Object.own_put ..),Objects.Object.own_put ..⟩

end JsProof.Test262.EvalSyntax
