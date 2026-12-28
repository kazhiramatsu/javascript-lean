import Test262EvalResultTransfer
import Test262WithEvalReference
import Test262RelationOrderRead
import ObjectLineage
import Test262AnnexPropertyHeap

/-!
Strict and sloppy PutValue for an unresolvable reference. A failing GetValue prevents evaluation of the entire member suffix, including under typeof. Fresh exceptions share their realm constructor and preserve the old heap nodes. Only constructor and prototype properties relevant to the tests are projected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceMissing
open Values (Text)
open GeneratorMeta (V key ascii str num fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open EvalResult (Site Engine)
open AnnexProperty (allowed permit)

abbrev Heap := Objects.Heap Unit
abbrev Completion := EvalResult.Completion
abbrev Reply := Completion × Heap
abbrev Scope := List Env.Record

inductive ErrorKind where
  | reference | harness
  deriving Lean.ToExpr, DecidableEq

def ErrorKind.name : ErrorKind → String
  | .reference => "ReferenceError"
  | .harness => "Test262Error"

def ErrorKind.ctor : ErrorKind → Nat
  | .reference => 3
  | .harness => 5

def ErrorKind.proto (e : ErrorKind) := e.ctor+1

def prototype (e : ErrorKind) : Object :=
  {prototype := some 1, properties := [hidden "constructor" (.object e.ctor) true]}

def global : Object := {prototype := some 1,properties := [
  hidden "eval" (.object 2) true,
  hidden "ReferenceError" (.object 3) true,
  (key "Test262Error",.data (.object 5) true true false)]}

def initial : Heap :=
  ⟨[global,{},fn 7 "eval" 1,fn 7 "ReferenceError" 1 [link 4 false],prototype .reference,
    fn 7 "Test262Error" 1 [link 6 true],prototype .harness,{prototype := some 1}],()⟩

def make (e : ErrorKind) (h : Heap) :=
  h.allocate {prototype := some e.proto}

def raise (e : ErrorKind) (h : Heap) : Reply :=
  let (id,t) := make e h
  (.thrown (.object id),t)

def reference (h : Heap) : V × Heap :=
  let (id,t) := make .reference h
  (.object id,t)

def ctx (x : String) (strict : Bool) : Env.Context Unit :=
  {WithEval.context Unit x strict with referenceError := reference}

def callback : Scope := [.frame 0,globalScope]

def assign (scope : Scope) (strict : Bool) (x : String) (v : V) (h : Heap) :
    Option Reply := do
  let c := ctx x strict
  let (.normal none,s) ← Env.resolve c h scope | none
  if strict then pure (raise .reference s)
  else
    let (.normal (),t) ← Env.write c s globalScope v | none
    pure (.normal v,t)

theorem strictFailure {x h scope} (unbound : Env.Resolves (ctx x true) h scope (.normal none,h))
    (v : V) : assign scope true x v h = some (raise .reference h) :=
  repack (Env.resolve_iff.mpr unbound) rfl

theorem sloppyWrite {x h scope v t}
    (unbound : Env.Resolves (ctx x false) h scope (.normal none,h))
    (wrote : Env.write (ctx x false) h globalScope v = some (.normal (),t)) :
    assign scope false x v h = some (.normal v,t) :=
  repack (Env.resolve_iff.mpr unbound) (repack wrote rfl)

def chainTypeof (strict : Bool) (x : String) (scope : Scope) (h : Heap) :
    Option (Objects.Outcome Unit V) :=
  let c := ctx x strict
  chain (Env.resolve c h scope) fun owner t =>
    match owner with
    | none => some (.normal (str "undefined"),t)
    | some _ => none

/-- Reading the base of a member expression is required even under
typeof. Stop at the first abrupt completion, before evaluating a key. -/
def member (strict : Bool) (x : String) (scope : Scope) (h : Heap)
    (after : V → Heap → Option (Objects.Outcome Unit V)) :=
  let c := ctx x strict
  chain (Env.resolve c h scope) fun owner t =>
    chain (Env.read c t owner) fun pair u => after pair.2 u

theorem contrast {strict x scope h}
    (unbound : Env.Resolves (ctx x strict) h scope (.normal none,h))
    (after : V → Heap → Option (Objects.Outcome Unit V)) :
    chainTypeof strict x scope h = some (.normal (str "undefined"),h) ∧
    member strict x scope h after = some (.throwValue (reference h).1,(reference h).2) := by
  have clear := Env.resolve_iff.mpr unbound
  unfold chainTypeof member
  simp only [clear,chain]
  exact ⟨rfl,rfl⟩

theorem fresh (e : ErrorKind) (h : Heap) :
    ∃ i t, raise e h = (.thrown (.object i),t) ∧ h.node i = none ∧
      t.node i = some {prototype := some e.proto} ∧
      ∀ j old, h.node j = some old → t.node j = some old :=
  ⟨_,_,rfl,h.allocate_fresh {prototype := some e.proto},h.node_allocate {prototype := some e.proto},
    fun _ _ hit => Objects.Heap.allocate_preserves hit {prototype := some e.proto}⟩

def passAfter (r : Reply) (continuation : Heap → Option Reply) : Option Reply :=
  match r.1 with
  | .normal _ | .empty => continuation r.2
  | .thrown _ | .syntaxError => some r

theorem interrupted (e : ErrorKind) (h : Heap) (cont : Heap → Option Reply) :
    passAfter (raise e h) cont = some (raise e h) := rfl

def get (h : Heap) (i : Nat) (x : String) :=
  Objects.get (ctx x true).calls h i (key x) (.object i) 2

theorem observed {e : ErrorKind} {h : Heap} (old : h.node e.proto = some (prototype e)) :
    get (make e h).2 (make e h).1 "constructor" =
      some (.normal (.object e.ctor),(make e h).2) := by
  refine Objects.get_iff.mp ⟨some ⟨e.proto,(hidden "constructor" (.object e.ctor) true).2⟩,
    .parent (h.node_allocate {prototype := some e.proto}) rfl rfl ?_,.data⟩
  exact .own (Objects.Heap.allocate_preserves old _) rfl

end JsProof.Test262.ReferenceMissing
