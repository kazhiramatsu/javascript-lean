import Test262AnnexBinding
import ObjectDefineOwn

/-!
The pinned fnGlobalObject helper supplies the current Script global identity. Reserve that identity in the function heap, with independent mutable global property updates. Define an ordinary writable data property via the full descriptor algorithm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexOverwrite
open Objects (Object ObjectId Descriptor)
open GeneratorMeta (key num str objectProto World repack unpack)
open AnnexEval (State V)

structure Flags where
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr, DecidableEq

def Flags.data (flags : Flags) (v : V) : Descriptor :=
  .data v true flags.enumerable flags.configurable

def writable : Flags := ⟨true,false⟩
def initial : Object := {prototype := some objectProto}
def base : World := {helpers := .plain}
def globalId := base.heap.nodes.length

def realm : State :=
  let (_,functions) := base.fresh .plain initial
  {globals := initial,functions}

theorem global_ready :
    realm.functions.heap.node globalId = some realm.globals ∧
    realm.globals.own (key "f") = none ∧ realm.globals.extensible = true :=
  ⟨rfl,rfl,rfl⟩

def define (s : State) (flags : Flags) (v : V) : Option State := do
  let obj ← Objects.Properties.define s.globals (key "f") (.full (flags.data v))
  pure {s with globals := obj}

def put (s : State) (flags : Flags) (v : V) :=
  {s with globals := s.globals.put (key "f") (flags.data v)}

theorem defined {s flags v t} (ok : define s flags v = some t) :
    Objects.Properties.Applied s.globals (key "f") (.full (flags.data v)) t.globals ∧
    t.functions = s.functions ∧ t.locals = s.locals := by
  obtain ⟨_,found,eq⟩ := unpack ok
  cases eq
  exact ⟨Objects.Properties.define_iff.mp found,rfl,rfl⟩

theorem on_fresh {s : State} (empty : s.globals = initial) (flags v) :
    define s flags v = some (put s flags v) := by
  unfold define put
  rw [empty]
  rfl

theorem own_put (s flags v) :
    (put s flags v).globals.own (key "f") = some (flags.data v) :=
  Object.own_put ..

/-- ObjectLiteral NamedEvaluation gives the anonymous value function
the property name value. Its object is distinct from the later f. -/
def anonymous (text : Values.Text) : State :=
  let (id,h) := realm.functions.ordinary "value"
  {realm with functions := h,returns := [(id,.text text)]}

def original : V := .object (globalId + 2)
def replacement : V := .object (globalId + 4)

def first (text : Values.Text) := put (anonymous text) writable original

theorem before (text) :
    define (anonymous text) writable original = some (first text) ∧
    AnnexEval.invoke (first text) original = some (.primitive (.text text)) ∧
    original ≠ replacement :=
  ⟨on_fresh rfl _ _,rfl,by decide⟩

end JsProof.Test262.AnnexOverwrite
