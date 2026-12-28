import Test262FunctionResolutionFunctions

/-!
The destination of a var initializer is updated only when the call completes normally. A throw suppresses the remainder of the function and preserves state. x=x resolves and reads x before attempting a write, including in sloppy code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter setup declare invoke bodyAt World Closure)
open VariableGlobal (value global store erase world)
open VariableHoist (populate allocate reserve)

namespace Effects

open BlockAbrupt (follow)
open ReturnFlow (leave)
abbrev Action := TryFlow.Action Object V

def getX (g : Object) := value g (.name "x")

def setX (strict : Bool) (v : V) : Action := fun g => do
  if strict && (g.own (key "x")).isNone then none
  let t ← LexicalDynamic.put g (key "x") v
  pure (.normal (some v),t)

def localCall (strict : Bool) (v : V) : Action := fun g => do
  let f := (enter strict [] []).assign "x" .undef
  let active := f.assign "x" v
  pure (.returned (← active.get "x"),g)

def returnX : Action := fun g => do pure (.returned (← getX g),g)

def abrupt (strict : Bool) (e : V) (rest : Action) : Action :=
  let f := (enter strict ["message"] [e]).assign "x" (num 1)
  let first : Action := fun g => do pure (.thrown (← f.get "message"),g)
  follow first rest

/-- Evaluation of the right-hand side precedes the outer assignment. -/
def initializer (x : String) (body : Action) (g : Object) : Option (Except V V × Object) := do
  let (answer,t) ← ReturnFlow.invoke .undef body g
  match answer with
  | .error e => pure (.error e,t)
  | .ok v => pure (.ok v,← LexicalDynamic.put t (key x) v)

theorem throws (strict e tail g name) :
    ReturnFlow.Invocation .undef (abrupt strict e tail) g (.error e) g ∧
    initializer name (abrupt strict e tail) g = some (.error e,g) :=
  ⟨ReturnFlow.invoke_iff.mp rfl,rfl⟩

theorem local_result (strict v g) :
    ReturnFlow.Invocation .undef (localCall strict v) g (.ok v) g :=
  ReturnFlow.invoke_iff.mp rfl

def nullResult (strict : Bool) : Option V := do
  let (.ok _,t) ← initializer "x" (localCall strict (.primitive .null)) (global "x") | none
  getX t

theorem null_done (strict) : nullResult strict = some (.primitive .null) := rfl

def conditional (g : Object) : Option Bool := do
  let attempt := follow (VariableHoist.selfAssign (key "x")) (fun u => some (.thrown VariableHoist.failure,u))
  let (.thrown ex,_) ← attempt g | none
  -- The first tag denotes an ordinary ReferenceError, the second
  -- the synthetic Test262Error thrown only after a normal assignment.
  pure (decide (ex = VariableHoist.reference))

theorem before (g : Object) (missing : g.own (key "x") = none) : conditional g = some true := by
  have fails : VariableHoist.selfAssign (key "x") g = some (.thrown VariableHoist.reference,g) := by
    rw [VariableHoist.selfAssign,missing]
  exact repack (BlockAbrupt.threw fails _) rfl

theorem ordinary {g : Object} {v e c} (hit : g.own (key "x") = some (.data v true e c)) :
    conditional g = some false :=
  repack (BlockAbrupt.follow_iff.mpr (.more (q := .thrown VariableHoist.failure)
    (u := g) (VariableHoist.self_bound hit) rfl)) rfl

def uncaptured (strict : Bool) (localX : Bool) : Option (List V) := do
  let g := global "__x"
  let fault ← conditional g
  let body := if localX then localCall strict (flag true) else follow (setX strict (num 1)) returnX
  let (.ok _,h) ← initializer "__x" body g | none
  let v ← value h (.name "__x")
  if localX then pure [flag fault,v,flag (← conditional h)]
  else pure [flag fault,v,← getX h]

theorem scope (strict) :
    uncaptured strict true = some [flag true,flag true,flag true] ∧
    uncaptured false false = some [flag true,num 1,num 1] ∧ uncaptured true false = none :=
  ⟨rfl,rfl,rfl⟩

theorem creates_global :
    ∃ t, initializer "__x" (follow (setX false (num 1)) returnX) (global "__x") =
      some (.ok (num 1),t) ∧
      t.own (key "x") = some (.data (num 1) true true true) ∧
      t.own (key "__x") = some (.data (num 1) true true false) := ⟨_,rfl,rfl,rfl⟩

def catchValue (strict : Bool) (v : V) : Option (List V) := do
  let remaining := localCall strict (num 1)
  let (.error e,t) ← initializer "x" (abrupt strict v remaining) (global "x") | none
  pure [e,← getX t]

theorem caught (strict v) : catchValue strict v = some [v,.undef] := rfl

def complete (strict bare : Bool) : Option (List V) := do
  let body := if bare then follow (setX strict (num 1)) (leave .undef) else setX strict (flag true)
  let (.ok v,t) ← ReturnFlow.invoke .undef body (global "x") | none
  pure [v,← getX t]

theorem no_value (strict) :
    complete strict false = some [.undef,flag true] ∧ complete strict true = some [.undef,num 1] := by
  cases strict <;> exact ⟨rfl,rfl⟩

end Effects

end JsProof.Test262.FunctionResolution
