import Test262SuperMethodRead

/-!
Arrow functions and direct eval add distinct environments without
adding a this binding. Their searches stop at the surrounding method.
A plain function in between would stop this search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

structure Scope where
  home : ObjectId
  self : ObjectId
  strict : Bool

inductive Environment where
  | method (scope : Scope)
  | eval | arrow | ordinary

def seek : List Environment → Option Scope
  | [] | .ordinary::_ => none
  | .method s::_ => some s
  | .eval::rest | .arrow::rest => seek rest

inductive FoundMethod (s : Scope) : List Environment → Prop where
  | here : FoundMethod s (.method s::tail)
  | nestedEval : FoundMethod s tail → FoundMethod s (.eval::tail)
  | lexical : FoundMethod s tail → FoundMethod s (.arrow::tail)

theorem seek_iff {s : Scope} {env : List Environment} : seek env = some s ↔ FoundMethod s env := by
  constructor
  · intro result
    induction env with
    | nil => cases result
    | cons e tail ih =>
      cases e with
      | method => cases result;exact .here
      | eval => exact .nestedEval (ih result)
      | arrow => exact .lexical (ih result)
      | ordinary => cases result
  · intro ok
    induction ok with
    | here => rfl
    | nestedEval _ ih | lexical _ ih => exact ih

def Form.frames (s : Scope) : Form → List Environment
  | .direct => [.method s]
  | .arrow => [.arrow,.method s]
  | .evaluated _ => [.eval,.method s]

theorem inherited (s : Scope) (f : Form) : FoundMethod s (f.frames s) := by
  cases f with
  | direct => exact .here
  | arrow => exact .lexical .here
  | evaluated => exact .nestedEval .here

def Query.valid (q : Query) : Bool :=
  match q.form with
  | .evaluated text => decide ((Read.inner text).map Name.text = some q.name.text)
  | _ => true

theorem eval_source {q : Query} {text : Text} (direct : q.form = .evaluated text)
    (ok : q.valid = true) :
    ∃ n, Read.inner text = some n ∧ n.text = q.name.text := by
  rw [Query.valid,direct] at ok
  exact Assign.map_some (of_decide_eq_true ok)

def Scope.receiver (s : Scope) := constant (.object s.self)
def Name.index (n : Name) := constant (.primitive (.text n.text))

def Query.run (q : Query) (s : Scope) (h : World) : Option (Outcome State V) := do
  guard q.valid
  let f ← seek (q.form.frames s)
  SuperRef.evaluate plain f.home f.receiver q.name.index h

theorem direct_equivalence {q : Query} (valid : q.valid = true) (s : Scope) (h : World) :
    q.run s h = SuperRef.evaluate plain s.home s.receiver q.name.index h := by
  rw [Query.run,valid,seek_iff.mpr (inherited s _)]
  rfl

def install (host : Host) (h : World) (home : ObjectId) : Option (ObjectId × World) := do
  let o ← h.node home
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  let enum := match host with | .literal => true | .cls => false
  return (fn,t.setNode home (o.put (key "method") (.data (.object fn) true enum true)))

def enter (strict : Bool) (h : World) (home self method : ObjectId) : Option Scope := do
  guard (decide (ObjectBox.read h home (key "method") = some (.object method)))
  guard (decide (ObjectBox.read h self (key "method") = some (.object method)))
  guard (decide (h.node method = some (ObjectBox.functionObject 0)))
  return ⟨home,self,strict⟩

theorem entered {strict : Bool} {h : World} {home self method : ObjectId} {scope : Scope}
    (ok : enter strict h home self method = some scope) :
    scope = ⟨home,self,strict⟩ ∧
    ObjectBox.read h home (key "method") = some (.object method) ∧
    ObjectBox.read h self (key "method") = some (.object method) ∧
    h.node method = some (ObjectBox.functionObject 0) := by
  unfold enter at ok
  obtain ⟨_,defined,ok⟩ := unpack ok
  obtain ⟨_,called,ok⟩ := unpack ok
  obtain ⟨_,fn,done⟩ := unpack ok
  cases done
  exact ⟨rfl,of_decide_eq_true (guarded defined),of_decide_eq_true (guarded called),
    of_decide_eq_true (guarded fn)⟩
end JsProof.Test262.SuperMethod
