import Test262AnnexResolutionLookup
import Test262AsyncFactoryObject
import Test262ForOfArrayNext
import ObjectForInWalk

/-!
EvalDeclarationInstantiation creates ordinary, generator, async and async-generator functions using different prototype identities. Variable declarations have no initializer and every loop completes without making an assignment. The projection excludes invocation or resumption of these functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexResolution
open AnnexEval (V State Form)
open GeneratorMeta (key str repack unpack)
open GeneratorMeta (World fn link tagged functionProto)

inductive Kind where
  | ordinary | generator | asynchronous | stream
  deriving Lean.ToExpr, DecidableEq

inductive Header where
  | statement | classic | enumerate | iterate
  deriving Lean.ToExpr, DecidableEq

inductive Declaration where
  | hoist (kind : Kind)
  | variableName (header : Header)
  deriving Lean.ToExpr, DecidableEq

/-- Function prototype roots are distinct. Reserve the additional
asynchronous parents just after the global. Only parent identity, tags,
arity, name, ownership of prototype and constructibility can be read. -/
def asyncParent := AnnexOverwrite.globalId + 1
def streamParent := asyncParent + 1
def streamProto := streamParent + 1

def caller : State :=
  let w := AnnexOverwrite.realm.functions
  let a := w.fresh .plain {prototype := some functionProto,properties := [tagged "AsyncFunction"]}
  let b := a.2.fresh .plain {prototype := some functionProto, properties := [link streamProto false true,tagged "AsyncGeneratorFunction"]}
  let c := b.2.fresh .plain {properties := [tagged "AsyncGenerator"]}
  {AnnexOverwrite.realm with functions := c.2}

def allocate (w : World) : Kind → Objects.ObjectId × World
  | .ordinary => w.ordinary "err"
  | .generator => w.generator "err" {}
  | .asynchronous => AsyncFactory.allocate w asyncParent "err" 0
  | .stream =>
    let (i,u) := w.fresh .instanceProto {prototype := some streamProto}
    u.fresh (.generator {}) (fn streamParent "err" 0 [link i true])

def canFunction (g : Objects.Object) : Bool :=
  match g.own (key "err") with
  | none => g.extensible
  | some d => d.configurable

/-- Restrict to absent or configurable globals. The descriptor update
precedes the separate Set of the very same function value. -/
def installFunction (s : State) (k : Kind) : Option State := do
  guard (canFunction s.globals)
  let (i,w) := allocate s.functions k
  let g ← Objects.Properties.define s.globals (key "err") (.full (.fresh (.object i)))
  let u ← LexicalDynamic.put g (key "err") (.object i)
  guard (u.own (key "err") = some (.fresh (.object i)))
  pure {s with globals := u, functions := w}

def array := ForOf.Sparse.empty
def arrayHeap := ForOf.Sparse.realm array

def noIterations : Header → Option V
  | .statement => some .undef
  | .classic => if Values.Datum.truth (.flag false) then none else some .undef
  | .enumerate => do
    let ([],_) ← Objects.ForIn.run Objects.ForIn.still 12 arrayHeap (Objects.ForIn.start 0) | none
    pure .undef
  | .iterate => do
    let (.done,_) ← ForOf.Sparse.step .direct array 0 | none
    pure .undef

theorem zero_cases (h) : noIterations h = some .undef := by
  cases h <;> rfl

theorem no_key : Objects.ForIn.Walk Objects.ForIn.still arrayHeap
    (Objects.ForIn.start 0) [] arrayHeap :=
  Objects.ForIn.sound (fuel := 12) rfl

theorem no_item : ForOf.Sparse.step .direct array 0 = some (.done,arrayHeap) := rfl

def step (s : State) : Declaration → Option State
  | .hoist k => installFunction s k
  | .variableName h => do
    let g ← LexicalDynamic.declare s.globals (key "err") true
    let _ ← noIterations h
    pure {s with globals := g}

theorem preserve {s : State} {d}
    (present : s.globals.own (key "err") = some d) (h) :
    step s (.variableName h) = some s :=
  repack (LexicalDynamic.declare_existing present true) (repack (zero_cases h) rfl)

theorem declared {s k t} (ok : step s (.hoist k) = some t) :
    let pair := allocate s.functions k
    t.functions = pair.2 ∧ t.globals.own (key "err") = some (.fresh (.object pair.1)) ∧
    ∃ g, Objects.Properties.Applied s.globals (key "err")
      (.full (.fresh (.object pair.1))) g ∧ LexicalDynamic.put g (key "err") (.object pair.1) = some t.globals := by
  change installFunction s k = _ at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨g,defined,ok⟩ := unpack ok
  obtain ⟨_,written,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  cases ok
  have slot : ∀ {P : Prop} [Decidable P] {u : Unit}, guard P = some u → P := by
    intro P _ u ok
    by_cases h : P
    · exact h
    · simp only [guard,h] at ok
      cases ok
  exact ⟨rfl,slot own,_,Objects.Properties.define_iff.mp defined,written⟩

end JsProof.Test262.AnnexResolution
