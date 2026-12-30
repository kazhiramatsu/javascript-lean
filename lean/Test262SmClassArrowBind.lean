import Test262SmClassEvalLinks

/-!
Store lexical arrows as ordinary function objects with distinct identity. The captured entry is consulted on each invocation, including after its constructor returns or throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassArrow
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

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)

inductive Code where | read | construct
  deriving Lean.ToExpr, DecidableEq

structure Closure where
  name : String
  id : Nat
  home : Nat
  code : Code

def fn : Object := {prototype := some functionPrototype}

-- Each program has a single derived activation. Its globally fresh child
-- constructor identifies that activation. No this value is stored here.
def save (s : Activation) (x : String) (code : Code) : Closure × Activation :=
  let (i,h) := s.frame.env.h.allocate fn
  (⟨x,i,s.frame.child.ctor,code⟩,{s with frame:=(s.frame.withHeap h).write x (.value (.object i))})

structure Live (c : Closure) (s : Activation) : Prop where
  frame : c.home = s.frame.child.ctor
  slot : s.frame.variable c.name = some (.value (.object c.id))
  allocated : s.frame.env.h.node c.id = some fn

theorem saved (s : Activation) (x : String) (code : Code) :
    let (c,t) := save s x code
    Live c t ∧ s.frame.env.h.node c.id = none ∧ c.code = code ∧
    t.frame.self = s.frame.self ∧ t.errors = s.errors := by
  refine ⟨⟨rfl,?_,s.frame.env.h.node_allocate fn⟩,s.frame.env.h.allocate_fresh fn,rfl,rfl,rfl⟩
  change Classes.lookup x ((x,_)::_) = _
  rw [Classes.lookup,ite_eq_left rfl]

theorem Live.alongside {c s} (live : Live c s) {x} (other : c.name ≠ x) (code : Code) :
    Live c (save s x code).2 := by
  refine ⟨live.frame,?_,Heap.allocate_preserves live.allocated fn⟩
  change Classes.lookup c.name ((x,_)::_) = _
  rw [Classes.lookup,ite_eq_right other]
  exact live.slot

theorem Live.distinct {c s} (live : Live c s) (x : String) (code : Code) :
    c.id ≠ (save s x code).1.id := by
  intro eq
  have hit := live.allocated
  rw [eq] at hit
  cases hit.symm.trans (saved s x code).2.1

theorem Live.note {c s} (live : Live c s) (ev : Classes.Derived.Event) :
    Live c {s with frame:=s.frame.note ev} := ⟨live.frame,live.slot,live.allocated⟩

theorem Live.bound {c s} (live : Live c s) : Live c (bound s) :=
  ⟨live.frame,live.slot,Heap.allocate_preserves live.allocated _⟩

abbrev Super := Activation → SmClassEval.ResultOf

def call (super : Super) (c : Closure) (s : Activation) : SmClassEval.ResultOf :=
  match c.code with
  | .read => execute .read s
  | .construct => super s

-- Reading a saved variable requires both its actual allocated object and
-- the owning activation. Discharge these obligations at each invocation.
structure Invoked (super : Super) (c : Closure) (s : Activation)
    (out : EvalResult.Completion) (t : Activation) : Prop where
  linked : Live c s
  called : call super c s = (out,t)

def denied (s : Activation) : Activation :=
  ⟨s.frame.note .readThis,next .reference s.errors⟩

def read (s : Activation) : Activation := {s with frame:=s.frame.note .readThis}

theorem early {s c} (live : Live c s) (reader : c.code = .read)
    (unbound : s.frame.self = none) (ready : Ready s.errors) (super : Super) :
    Invoked super c s (.thrown (.object s.errors.nodes.length)) (denied s) ∧
    Checked .reference s.errors (denied s).errors ∧ Live c (denied s) ∧
    (denied s).frame.self = none := by
  refine ⟨⟨live,?_⟩,ready.checked .reference,⟨live.frame,live.slot,live.allocated⟩,unbound⟩
  rw [call,reader,execute,(SmClassEval.before unbound false).2]
  rfl

theorem late {s c i} (live : Live c s) (reader : c.code = .read)
    (old : s.frame.self = some i) (super : Super) :
    Invoked super c s (.normal (.object i)) (read s) := by
  refine ⟨live,?_⟩
  rw [call,reader,execute]
  exact (SmClassEval.after old).2.1

theorem lexical_super {s c} (live : Live c s) (construct : c.code = .construct)
    (unset : s.frame.self = none) :
    Invoked bindNow c s (.normal (.object s.frame.env.h.nodes.length)) (bound s) := by
  refine ⟨live,?_⟩
  rw [call,construct]
  exact (SmClassEval.initialize_once unset).2.2

end JsProof.Test262.SmClassArrow
