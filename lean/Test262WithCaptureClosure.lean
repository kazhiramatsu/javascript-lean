import Test262WithCaptureControl

/-!
A closure stores a lexical chain, while invocation supplies the current heap. The owner field is checked by resolving the name anew. Distinct object, local, parameter and enclosing placements flow through the ordinary return boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open Objects
open GeneratorMeta (key unpack repack)
open WithEval (environment globalScope)

def returning (name : String) (owner : Record) : Action := fun s => do
  let (v,t) ← load name owner s
  pure (.returned v,⟨s.chain,t⟩)

def returned (body : Action) (s : State) : Option (V × Store) := do
  let (.ok v,t) ← ReturnFlow.invoke .undef body s | none
  pure (v,t.heap)

def capture (asName name : String) (owner : Record) (records : Chain) : WithEval.RHS Memory :=
  fun h =>
    let (id,t) := h.allocate { properties := GeneratorMeta.metadata asName 0 }
    some (.object id,{ t with extra := {t.extra with code :=
      (id,⟨name,records,owner⟩)::t.extra.code} })

def find (id : Nat) : List (Nat × Closure) → Option Closure
  | [] => none
  | (k,c)::rest => if id = k then some c else find id rest

theorem saved (asName x owner records h) :
    ∃ i t, capture asName x owner records h = some (.object i,t) ∧
      find i t.extra.code = some ⟨x,records,owner⟩ ∧
      (∀ id old, h.node id = some old → t.node id = some old) := by
  refine ⟨_,_,rfl,?_,fun _ _ hit => Heap.allocate_preserves hit _⟩
  rw [find,ite_eq_left rfl]

def Closure.run (c : Closure) (h : Store) :=
  returned (returning c.name c.owner) ⟨c.saved,h⟩

theorem invoked {c : Closure} {h v t} :
    c.run h = some (v,t) ↔ WithEval.fetch (ctx c.name) c.saved c.owner h = some (v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,ran,ok⟩ := unpack ok
    obtain ⟨r,body,discharge⟩ := ReturnFlow.invoke_iff.mp ran
    obtain ⟨⟨w,g⟩,got,body⟩ := unpack body
    cases body
    cases discharge
    cases ok
    exact got
  · intro ok
    exact repack (ReturnFlow.invoke_iff.mpr
      (ReturnFlow.returns (body := returning c.name c.owner) (s := ⟨c.saved,h⟩)
        (x := v) (t := ⟨c.saved,t⟩) (repack ok rfl) _)) rfl

def call (ref : String) (s : State) : Option (V × Store) := do
  let (.object i,h) ← load ref globalScope s | none
  let c ← find i h.extra.code
  c.run h

def close (destination name : String) (owner : Record) :=
  write destination globalScope (capture destination name owner) true

theorem live_cell (g localValue : V) :
    let h := (make [variableSlot "x" g] [data "x" localValue]).heap
    Closure.run ⟨"x",[globalScope],globalScope⟩ h = some (g,h) ∧
    Closure.run ⟨"x",[environment,globalScope],environment⟩ h = some (localValue,h) :=
  ⟨rfl,rfl⟩

inductive Placement where
  | parameter | localVar | field | outer
  deriving Repr, DecidableEq, Lean.ToExpr

def Placement.owner : Placement → Record
  | .parameter | .localVar => .frame 0
  | .field => environment
  | .outer => .frame 1

def activation (location : Placement) (v : V) : State :=
  let props := match location with
    | .field => [data "x" v]
    | _ => []
  let m : Memory := match location with
    | .parameter | .localVar => {inner := some v}
    | .outer => {outer := some v}
    | .field => {}
  ⟨[.frame 0,.frame 1,globalScope],⟨[{},{properties := props}],m⟩⟩

def nested (location : Placement) (v : V) : Option (V × Store) :=
  returned (under (.object 1) (returning "x" location.owner)) (activation location v)

theorem from_activation (location v) :
    nested location v = some (v,(activation location v).heap) := by
  cases location <;> rfl

end JsProof.Test262.WithCapture
