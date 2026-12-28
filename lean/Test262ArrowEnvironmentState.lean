import Test262ArrowCapture
import Test262EvalScopesFrame
import ObjectAssignmentEnv

/-!
Capture environments and the lexical receiver. The only retained closure
in these programs is a fresh arrow. Its body reads the current store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

/-- The two calls to eval in the nested case share neither a code object nor
an invocation. The outer evaluator is allowed to invoke foo. The evaluator
inside foo only accepts the projection of the lexical this value. -/
inductive Code where
  | receiver | make | assign (n : Nat) | invoke
  deriving Repr, DecidableEq, Lean.ToExpr

def decodeTokens : Tokens → Option Code
  | [⟨.word "this",_⟩] => some .receiver
  | [⟨.lp,_⟩,⟨.rp,_⟩,⟨.arrow,false⟩,⟨.word "this",_⟩] => some .make
  | [⟨.word "a",_⟩,⟨.eq,_⟩,⟨.number n,_⟩] => some (.assign n)
  | [⟨.word "foo",_⟩,⟨.lp,_⟩,⟨.rp,_⟩,⟨.lp,_⟩,⟨.rp,_⟩] => some .invoke
  | _ => none

def decode (source : Text) : Option (EvalResult.Decoded Code) := do
  pure (.body false (← decodeTokens (← AnnexConflict.rescan source)))

theorem decoded {source k} (ok : decode source = some k) :
    ∃ c ts, k = .body false c ∧ AnnexConflict.Recovered source ts ∧
      decodeTokens ts = some c := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨c,read,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,rfl,AnnexConflict.rescan_sound scan,read⟩

inductive Body where
  | receiver | again (source : Text) | name (owner : Record)
  | writeFoo (n : Nat) | parameter

def Body.nameLength : Body → String × Nat
  | .writeFoo _ => ("af",1)
  | .parameter => ("f",0)
  | _ => ("",0)

def Body.node (b : Body) := fn 6 b.nameLength.1 b.nameLength.2

structure Arrow where
  id : ObjectId
  chain : Chain
  receiver : V
  strict : Bool
  body : Body

/-- Scope exit restores the caller's environment and receiver, retaining
mutations, newly allocated functions and captured references. -/
structure World where
  scope : State
  latest : Option Arrow := none
  entered : List Code := []

def World.restore (w : World) (caller : State) : World :=
  { w with scope := { caller with heap := w.scope.heap } }

def World.move (w : World) (h : Store) := {w with scope := {w.scope with heap := h}}

def World.create (w : World) (strict : Bool) (b : Body) : V × World :=
  let (id,h) := w.scope.heap.allocate b.node
  let captured := Arrow.mk id w.scope.chain w.scope.receiver strict b
  (.object id,{w.move h with latest := some captured})

def Arrow.activate (c : Arrow) (w : World) : World :=
  {w with scope := { w.scope with chain := .frame 10 :: c.chain, receiver := c.receiver }}

theorem created (w : World) (strict : Bool) (b : Body) :
    let result := w.create strict b
    ∃ a, result.1 = .object a.id ∧ result.2.latest = some a ∧
      w.scope.heap.node a.id = none ∧ result.2.scope.heap.node a.id = some b.node ∧
      a.chain = w.scope.chain ∧ a.receiver = w.scope.receiver ∧ a.strict = strict ∧
      a.body = b := by
  exact ⟨⟨_,_,_,_,_⟩,rfl,rfl,w.scope.heap.allocate_fresh b.node,
    w.scope.heap.node_allocate b.node,rfl,rfl,rfl,rfl⟩

theorem activate_after_exit (a : Arrow) (w : World) (caller : State) :
    let s := (a.activate (w.restore caller)).scope
    s.chain = .frame 10 :: a.chain ∧ s.receiver = a.receiver ∧ s.heap = w.scope.heap ∧
      s.outer = caller.outer := ⟨rfl,rfl,rfl,rfl⟩

theorem latest_value (a : Arrow) (w : World) (caller : State) (i : Nat) (x : String) (v : V) :
    EvalScopes.findCell i x
      (a.activate ((w.move (EvalScopes.setCell w.scope.heap i x v)).restore caller)).scope.heap.extra =
      some v := EvalScopes.read_after ..

def World.read (w : World) (strict : Bool) (name : String) (owner : Record) :
    Option (V × World) := do
  let (v,h) ← WithEval.fetch (context name strict) w.scope.chain owner w.scope.heap
  pure (v,w.move h)

def Reads (w : World) (strict : Bool) (name : String) (owner : Record) (v : V) (t : World) :=
  ∃ h, Resolved w.scope strict name owner v h ∧ t = w.move h

theorem reads_iff {w : World} {strict name owner v t} :
    w.read strict name owner = some (v,t) ↔ Reads w strict name owner v t := by
  constructor
  · intro ok
    obtain ⟨⟨x,h⟩,read,ok⟩ := unpack ok
    cases ok
    exact ⟨h,WithEval.fetch_iff.mp read,rfl⟩
  · rintro ⟨h,r,rfl⟩
    exact repack (WithEval.fetch_iff.mpr r) rfl

def World.readObject (w : World) (strict : Bool) (name : String) (owner : Record)
    (expected : V) : Option World := do
  let (v,t) ← w.read strict name owner
  guard (v = expected)
  pure t

theorem readObject_iff {w : World} {strict name owner v t} :
    w.readObject strict name owner v = some t ↔ Reads w strict name owner v t := by
  constructor
  · intro ok
    obtain ⟨⟨x,u⟩,read,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    cases allowed same
    exact reads_iff.mp read
  · intro ok
    exact repack (reads_iff.mpr ok) (repack (permit rfl) rfl)

end JsProof.Test262.ArrowEnvironment
