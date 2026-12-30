import Test262SimpleFormalHead

/-!
Ordinary closure allocation and local self-reference. No call or arguments object is created by the expression itself. The parameter map lemma describes a later sloppy call separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormal
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)

def Head.display (h : Head) (inferred : String) := h.label.getD inferred

/-- A named ordinary expression creates an extra immutable local cell.
The enclosing environment is not updated by this operation. -/
def capture (outer : Env) (label : Option String) (v : V) : Env :=
  match label with
  | none => outer
  | some x => (outer.push (key x) ⟨none,false⟩).push (key x) ⟨some v,false⟩

def Scoped (outer : Env) (label : Option String) (v : V) : Prop :=
  let inside := capture outer label v
  inside.target = outer.target ∧
  (label = none → inside = outer) ∧
  (∀ x, label = some x →
    let env := outer.push (key x) ⟨none,false⟩
    env.read (.script false) (key x) = none ∧
    env.initialize (key x) v = some inside ∧
    TopLevel.find (key x) inside.locals = some ⟨some v,false⟩ ∧
    inside.read (.script false) (key x) = some v ∧
    ∀ y, key x ≠ key y → inside.read (.script false) (key y) =
      outer.read (.script false) (key y))

theorem captured (outer label v) : Scoped outer label v := by
  cases label with
  | none => exact ⟨rfl,fun _ => rfl,fun _ h => nomatch h⟩
  | some x =>
    refine ⟨rfl,fun h => (nomatch h),?_⟩
    rintro name h
    cases h
    exact ⟨TopLevel.read_head ..,TopLevel.initialize_head ..,
      TopLevel.find_head ..,TopLevel.read_head ..,
      fun _ ne => (TopLevel.read_other _ _ ne _).trans (TopLevel.read_other _ _ ne _)⟩

def Created (h : Head) (inferred : String) (s : Heap Unit) (outer : Env) : Prop :=
  let name := h.display inferred
  let n := h.params.length
  let (i,t) := ordinary s name n
  let p := s.nodes.length
  i = p + 1 ∧ s.node p = none ∧ s.node i = none ∧
  t.node p = some (ordinaryPrototype i) ∧ t.node i = some (ordinaryFunction name n p) ∧
  (∀ j o, s.node j = some o → t.node j = some o) ∧
  Scoped outer h.label (.object i) ∧
  Get deny t i (key "length") (.object i) 1 (.normal (num n),t) ∧
  Get deny t i (key "name") (.object i) 1 (.normal (str name),t) ∧
  Get deny t i (key "prototype") (.object i) 1 (.normal (.object p),t) ∧
  Get deny t p (key "constructor") (.object p) 1 (.normal (.object i),t)

theorem created (h inferred s outer) : Created h inferred s outer := by
  obtain ⟨a,b,c,d,e,f,_⟩ := FunctionNew.pair s (h.display inferred) h.params.length
  obtain ⟨ctor,proto,len,named⟩ := FunctionNew.metadata
    (ordinary s (h.display inferred) h.params.length).1 (h.display inferred)
    h.params.length s.nodes.length
  exact ⟨a,b,c,d,e,f,captured ..,⟨_,.own e len,.data⟩,⟨_,.own e named,.data⟩,
    ⟨_,.own e proto,.data⟩,⟨_,.own d ctor,.data⟩⟩

theorem repeated (x : String) :
    (Head.mk none [x,x]).allowed false = true ∧
    (Head.mk none [x,x]).allowed true = false ∧
    Arguments.Selection.linked false 1 [x,x] 0 = false ∧
    Arguments.Selection.linked false 2 [x,x] 0 = false ∧
    Arguments.Selection.linked false 2 [x,x] 1 = true := by
  refine ⟨rfl,duplicate_forbidden _ ?_,Arguments.Selection.duplicate_last x⟩
  intro h
  exact (List.nodup_cons.mp h).1 (.head _)

end JsProof.Test262.SimpleFormal
