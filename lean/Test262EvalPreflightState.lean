import Test262EvalPreflightSource
import Test262GeneratorMetaGraph

/-!
Ordinary isolated global and error prototypes. Script-level var cells are created before preventing extensions. Early declaration failure allocates an exception but leaves every existing binding and descriptor unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

inductive ErrorKind where
  | syntaxError | typeError
  deriving DecidableEq, Lean.ToExpr

def ErrorKind.ctor : ErrorKind → Nat
  | .syntaxError => 0
  | .typeError => 2

def ErrorKind.verdict : ErrorKind → Verdict
  | .syntaxError => .syntaxError
  | .typeError => .typeError

def ErrorKind.instanceObject (e : ErrorKind) : Object := {prototype := some (e.ctor+1)}

def errors : World := {
  helpers := .plain
  heap := ⟨[{properties := [link 1 false]},
    {properties := [hidden "constructor" (.object 0) true]},
    {properties := [link 3 false]},
    {properties := [hidden "constructor" (.object 2) true]}],()⟩
  slots := [(0,.ctor),(1,.plain),(2,.ctor),(3,.plain)] }

def nan : Descriptor := .data (.primitive (.number .nan)) false false false
def realm : Object := {properties := [(key "NaN",nan)]}

theorem nan_restricted :
    canVar realm "NaN" = true ∧ canFunction realm "NaN" = false := ⟨rfl,rfl⟩

def prep : List String → Object → Option Object
  | [], g => some g
  | x::xs,g => do prep xs (← LexicalDynamic.declare g (key x) false)

/-- The start projection includes already-initialized outer lexical cells.
The trace records an installed binding even when its private record goes away. -/
structure State where
  world : World := errors
  globalObj : Object
  outer : List (String × V)
  creation : Option (Destination × String × V) := none

def Shell.outer : Shell → List (String × V)
  | .letX _ | .localThrow | .globalCatch => [("x",.undef)]
  | _ => []

def enter (sh : Shell) : Option State := do
  let g ← prep sh.slots realm
  let h ← if sh.sealed then do
      let after := {g with extensible := false}
      let flag := !after.extensible
      guard flag
      LexicalDynamic.put after (key "nonExtensible") (.primitive (.flag flag))
    else pure g
  pure {globalObj := h,outer := sh.outer}

def code (direct strict : Bool) (scope : Scope) (b : Body) (s : State) :=
  preflight scope direct strict s.globalObj b.declarations

def failure (e : ErrorKind) (s : State) : EvalResult.Completion × State :=
  let (id,h) := s.world.fresh .plain e.instanceObject
  (.thrown (.object id),{s with world := h})

theorem failure_heap (e : ErrorKind) (s : State) :
    ∃ i, (failure e s).1 = .thrown (.object i) ∧
      s.world.heap.node i = none ∧
      (failure e s).2.world.heap.node i = some e.instanceObject ∧
      GeneratorMeta.Chain (failure e s).2.world.heap (e.ctor+1) i 12 true ∧
      ∀ k o, s.world.heap.node k = some o → (failure e s).2.world.heap.node k = some o :=
  ⟨_,rfl,Objects.Heap.allocate_fresh _ e.instanceObject,
    Objects.Heap.node_allocate _ e.instanceObject,
    .found (Objects.Heap.node_allocate _ e.instanceObject) rfl,
    fun _ _ hit => Objects.Heap.allocate_preserves hit e.instanceObject⟩

def details (e : ErrorKind) (v : V) (s : State) : Option Bool := do
  let .object id := v | none
  let yes ← s.world.instanceTest v e.ctor
  let ctor ← s.world.data id (key "constructor")
  pure (yes && decide (ctor = .object e.ctor))

theorem distinct (g xs) :
    let s : State := {globalObj := g,outer := xs}
    let t := (failure .typeError s).2
    let u := (failure .syntaxError s).2
    details .typeError (.object 4) t = some true ∧
    details .syntaxError (.object 4) t = some false ∧
    details .typeError (.object 4) u = some false ∧
    details .syntaxError (.object 4) u = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

def commit (dest : Destination) (s : State) : Option Object :=
  match dest with
  | .privateEval => pure s.globalObj
  | .global => do
    guard (s.globalObj.own (key "x") = none)
    LexicalDynamic.declare s.globalObj (key "x") true
  | .caller => none

/-- The successful declaration understood by this evaluator is a single bare
var x. Reading a declaration in a failing preflight does not authorize its
successful execution. Fresh host and global records make this name absent. -/
def install (dest : Destination) (b : Body) (s : State) :
    Option (EvalResult.Completion × State) := do
  guard (b.declarations = [⟨.binding,"x"⟩])
  let g ← commit dest s
  let result := if b.directive then EvalResult.Completion.normal (str "use strict") else .empty
  pure (result,{s with globalObj := g,creation := some (dest,"x",.undef)})

def evaluate (scope : Scope) (direct strict : Bool) (b : Body) (s : State) :
    Option (EvalResult.Completion × State) :=
  match code direct strict scope b s with
  | .syntaxError => some (failure .syntaxError s)
  | .typeError => some (failure .typeError s)
  | .ready dest => install dest b s

def engine (scope : Scope) : Engine Body State := ⟨decode,evaluate scope⟩

theorem abort {scope direct strict b s} {e : ErrorKind} (cause : code direct strict scope b s = e.verdict) :
    evaluate scope direct strict b s = some (failure e s) ∧
    (failure e s).2.globalObj = s.globalObj ∧ (failure e s).2.outer = s.outer ∧
    (failure e s).2.creation = s.creation := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rw [evaluate,cause]
  cases e <;> rfl

end JsProof.Test262.EvalPreflight
