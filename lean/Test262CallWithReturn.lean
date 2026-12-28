import Test262CallWithCallee

/-!
A thrown value crosses the ordinary call boundary and reaches the outer catch after restoration of the outer chain. A returned value instead reaches the caller's assignment. Both paths retain the same mutations to the holder. The misspelled resukt is the actual global name in these Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)

namespace Exit

def initial (retn : Bool) (x n : V) : Machine :=
  let desc := if retn then variableSlot else data
  let global := [data "p1" x,data "__obj" (.object 1),desc "getRight" (.object 3),
    variableSlot "resukt" .undef]
  let holder := [data "p1" n,data "getRight" (.object 2)]
  {heap := ⟨[{properties := global},{properties := holder},
    fn 0 "getRight" 0,fn 0 "getRight" 0],{}⟩}

def activation (retn : Bool) (h : Store) : Machine :=
  let slot : Option V := if retn then some .undef else none
  ⟨[.frame 0,globalScope],{h with extra := {h.extra with inner := slot}}⟩

def replace (retn : Bool) : Action := fun s => do
  let c := {ctx "getRight" with load := fun h id =>
    if id = 0 then h.extra.inner else none}
  let (v,t) ← WithEval.assign c s.chain environment (fun h =>
    let (i,u) := h.allocate (fn 0 "getRight" 0)
    some (.object i,u)) s.heap
  let result := if retn then none else some v
  pure (.normal result,⟨s.chain,t⟩)

def leave (retn : Bool) : Action := fun s => do
  let (v,t) ← load "p1" environment s
  pure (if retn then .returned v else .thrown v,⟨s.chain,t⟩)

def body (retn : Bool) (next : V) :=
  underGlobal (follow (write "p1" environment (constant next)) (follow (replace retn) (leave retn)))

def invoke (retn : Bool) (next : V) (h : Store) :=
  ReturnFlow.invoke .undef (body retn next) (activation retn h)

/-- A local declaration is instantiated before entering with. Its initializer
still selects the property at the head of the chain. -/
theorem location (retn : Bool) (x n y : V) :
    ∃ t, invoke retn y (initial retn x n).heap =
      some ((if retn then .ok y else .error y),t) ∧
      t.chain = [.frame 0,globalScope] ∧
      t.heap.extra.inner = (if retn then some .undef else none) ∧
      read t.heap 0 "p1" = some x ∧ read t.heap 1 "p1" = some y ∧
      read t.heap 0 "getRight" = some (.object 3) ∧ read t.heap 1 "getRight" = some (.object 4) := by
  cases retn <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def restore (h : Store) := {h with extra := {h.extra with inner := none}}

def fromCall (next : V) : WithEval.RHS Memory := fun h => do
  let (.ok v,t) ← invoke true next h | none
  pure (v,restore t.heap)

def raised (next : V) : Action := fun s => do
  let (.error v,t) ← invoke false next s.heap | none
  pure (.thrown v,⟨s.chain,restore t.heap⟩)

def caught : TryFlow.Handler Machine V := fun _ =>
  write "resukt" globalScope (fun chain h => load "p1" globalScope ⟨chain,h⟩)

def exit (retn : Bool) (next : V) : Action :=
  if retn then write "resukt" globalScope (fun _ => fromCall next)
  else TryFlow.run .undef (raised next) (some caught) none

def callable (h : Store) (obj : ObjectId) (old outside : V) : Option V := do
  let .object i ← read h obj "getRight" | none
  let _ ← h.node i
  let make := fun v => FunctionReturn.Closure.mk (.constant v) false []
  let funcs := [(2,make old),(3,make outside),(4,make (flag false))]
  FunctionReturn.invoke ⟨h.nodes,{functions := funcs}⟩ i []

def run (retn : Bool) (x n old outside next : V) : Option (List V) := do
  let s ← normal (exit retn next) (initial retn x n)
  let h := s.heap
  pure [← read h 0 "p1",← callable h 0 old outside,← read h 1 "p1",
    ← callable h 1 old outside,← read h 0 "resukt"]

theorem observed (retn : Bool) (x n old outside next : V) :
    run retn x n old outside next =
      some [x,outside,next,flag false,if retn then next else x] := by
  cases retn <;> rfl

end Exit

end JsProof.Test262.CallWith
