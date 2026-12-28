import Test262EvalVisibilityExecute
import Test262Reflexivity

/-!
Model realm-local heaps and preserved identity across the only two admitted foreign references. Freshness of the new realm is supplied by the harness. The caller's names are ordinary nonconfigurable Script variables, while the called intrinsic belongs to the other realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalOtherRealm
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects.Compound
open EvalCells (Store root top readValue read_iff_value context absent absent_iff)
open EvalVisibility (Body Recovered inner recovered)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)

inductive Realm where
  | home | other
  deriving DecidableEq

structure Realms where
  home : Store
  other : Store

def Realms.atRealm (s : Realms) : Realm → Store
  | .home => s.home | .other => s.other

def Realms.write (s : Realms) (r : Realm) (t : Store) : Realms :=
  match r with
  | .home => {s with home := t} | .other => {s with other := t}

theorem read_after (s : Realms) (r : Realm) (t : Store) :
    (s.write r t).atRealm r = t := by cases r <;> rfl

theorem isolated (s : Realms) (r q : Realm) (t : Store) (diff : r ≠ q) :
    (s.write r t).atRealm q = s.atRealm q := by
  cases r <;> cases q <;> first | rfl | exact False.elim (diff rfl)

def evalObject := GeneratorMeta.fn GeneratorMeta.functionProto "eval" 1
def evalId := EvalCells.realm.functions.heap.nodes.length
def otherRef := evalId + 1
def otherEvalRef := evalId + 2

def fresh : Store :=
  let s := EvalCells.realm
  let (i,h) := s.functions.fresh .builtIn evalObject
  let g := s.globals.put (key "eval") (.data (.object i) true false true)
  {script := {s with functions := h, globals := g}}

/-- Foreign objects are only accessible through two interned names in the
caller. Never interpret a local object id as an id in a foreign heap. -/
def reference (i : Nat) : Option (Realm × Nat) :=
  if i = otherRef then some (.other,AnnexOverwrite.globalId)
  else if i = otherEvalRef then some (.other,evalId)
  else if i = evalId then some (.home,evalId)
  else none

theorem fresh_pair :
    fresh.heap.node evalId = some evalObject ∧
    fresh.script.functions.role evalId = .builtIn ∧
    fresh.heap.node otherRef = none ∧ fresh.heap.node otherEvalRef = none ∧
    reference evalId = some (.home,evalId) ∧
    reference otherRef = some (.other,AnnexOverwrite.globalId) ∧
    reference otherEvalRef = some (.other,evalId) ∧
    readValue fresh top root "eval" = some (.object evalId) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def callerFrame : Option Store := do
  let t ← fresh.declare "other"
  let s ← t.declare "otherEval"
  let f := s.script.functions
  let (i,f) := f.fresh .partialObject {}
  let (j,f) := f.fresh .builtIn {}
  let t ← ({s with script := {s.script with functions := f}} : Store).publish "other" (.object i)
  let .object g ← readValue t top root "other" | none
  guard (reference g = some (.other,AnnexOverwrite.globalId))
  let .object k ← readValue fresh top root "eval" | none
  guard (reference j = some (.other,k))
  t.publish "otherEval" (.object j)

def entry : Store :=
  let f := fresh.script.functions
  let g := (fresh.script.globals.put (key "other") (.data (.object otherRef) true true false)).put
    (key "otherEval") (.data (.object otherEvalRef) true true false)
  let f := (f.fresh .partialObject {}).2
  let f := (f.fresh .builtIn {}).2
  {script := {fresh.script with functions := f, globals := g}}

def initial : Realms := ⟨entry,fresh⟩

theorem launch : callerFrame = some entry := by kernel_rfl

theorem imported :
    readValue entry top root "other" = some (.object otherRef) ∧
    readValue entry top root "otherEval" = some (.object otherEvalRef) ∧
    readValue entry top root "eval" = some (.object evalId) ∧
    otherEvalRef ≠ evalId := ⟨rfl,rfl,rfl,by decide⟩

end JsProof.Test262.EvalOtherRealm
