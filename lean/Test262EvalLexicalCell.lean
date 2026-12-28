import Test262EvalStrictnessState
import Test262LexicalInitAccess
import Test262FunctionNewRead

/-!
Unlike an unresolvable name, a newly reserved lexical binding causes a ReferenceError even under typeof. An outer class declaration is a mutable lexical binding. Empty classes still allocate a fresh constructor and an ordinary prototype with reciprocal descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalLexical
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open GeneratorMeta (World fn link hidden)
open EvalResult (Site Engine)
open LexicalInit (Store Chain reserve initialized install access)
open EvalStrictness (reference inherited ctor)

inductive Kind where
  | mutable (initial : Option Nat)
  | constant
  | classDecl
  deriving Lean.ToExpr, DecidableEq

def Kind.fixed : Kind → Bool
  | .constant => true
  | _ => false

structure Declaration where
  name : String
  kind : Kind
  deriving Lean.ToExpr, DecidableEq

structure Binding where
  name : String
  site : Nat
  fixed : Bool

def select (name : String) : List Binding → Chain
  | [] => []
  | b :: rest => if name = b.name then LexicalInit.bind b.site b.fixed (select name rest)
    else none :: select name rest

structure State where
  next : Nat := 0
  active : List Binding := []
  memory : Store := []
  realm : AnnexEval.State := EvalStrictness.start

def enter (s : State) (d : Declaration) : State :=
  {s with
    next := s.next+1
    active := ⟨d.name,s.next,d.kind.fixed⟩ :: s.active
    memory := reserve s.next d.kind.fixed s.memory}

def leave (caller inside : State) : State := {inside with active := caller.active}

theorem shadows (s : State) (d : Declaration) :
    select d.name (enter s d).active =
        LexicalInit.bind s.next d.kind.fixed (select d.name s.active) ∧
    LexicalInit.lookup s.next (enter s d).memory = some ⟨d.kind.fixed,.tdz⟩ := by
  exact ⟨by simp [enter,select],LexicalInit.reserved ..⟩

theorem temporal (s : State) (d : Declaration) (strict : Bool) :
    access strict (select d.name (enter s d).active) .read (enter s d).memory =
      some (.error (.temporal s.next),(enter s d).memory) := by
  rw [(shadows s d).1]
  exact LexicalInit.temporal rfl (shadows s d).2 strict .read

def fail (s : State) : EvalResult.Completion × State :=
  (.thrown (reference s.realm).1,{s with realm := (reference s.realm).2})

def observe (s : State) (strict typeOf : Bool) (name : String) :
    Option (EvalResult.Completion × State) := do
  let (result,cells) ← access strict (select name s.active) .read s.memory
  let t := {s with memory := cells}
  match result with
  | .error .unresolvable =>
    if typeOf then pure (.normal (str "undefined"),t) else pure (fail t)
  | .error (.temporal _) => pure (fail t)
  | .error _ => none
  | .ok v =>
    guard (!typeOf)
    pure (.normal v,t)

theorem typeOf_tdz (s d strict) :
    observe (enter s d) strict true d.name = some (fail (enter s d)) := by
  exact repack (temporal s d strict) rfl

theorem typeOf_missing {s : State} {name} (strict : Bool)
    (absent : AsyncNamedScope.get (select name s.active) = none) :
    observe s strict true name = some (.normal (str "undefined"),s) ∧
    observe s strict false name = some (fail s) := by
  have miss : access strict (select name s.active) .read s.memory =
      some (.error .unresolvable,s.memory) := by
    unfold access
    rw [absent]
    rfl
  exact ⟨repack miss rfl,repack miss rfl⟩

def allocateClass (w : World) (name : String) : V × World :=
  let (p,t) := w.fresh .plain {prototype := some 0,properties :=
    [hidden "constructor" (.object (w.heap.nodes.length+1)) true]}
  let (f,u) := t.fresh .ctor (fn 1 name 0 [link p false])
  (.object f,u)

theorem classShape (w : World) (name : String) :
    ∃ f p,
      (allocateClass w name).1 = .object f ∧ w.heap.node f = none ∧
      (allocateClass w name).2.heap.node f = some (fn 1 name 0 [link p false]) ∧
      (allocateClass w name).2.heap.node p = some {prototype := some 0,properties :=
        [hidden "constructor" (.object f) true]} := by
  let proto : Object := {prototype := some 0,properties :=
    [hidden "constructor" (.object (w.heap.nodes.length+1)) true]}
  let p := (w.fresh .plain proto).1
  let t := (w.fresh .plain proto).2
  have fresh : t.heap.node (w.heap.nodes.length + 1) = none := by
    simpa only [World.fresh,Objects.Heap.allocate,t,List.length_append,List.length_cons,
      List.length_nil] using Objects.Heap.allocate_fresh t.heap (fn 1 name 0 [link p false])
  refine ⟨w.heap.nodes.length + 1,w.heap.nodes.length,?_,?_,?_,?_⟩
  · simp [allocateClass,World.fresh,Objects.Heap.allocate]
  · cases hit : w.heap.node (w.heap.nodes.length + 1) with
    | none => rfl
    | some obj =>
      have old : t.heap.node (w.heap.nodes.length + 1) = some obj := Objects.Heap.allocate_preserves hit proto
      rw [fresh] at old
      cases old
  · have hit := Objects.Heap.node_allocate t.heap (fn 1 name 0 [link p false])
    simpa only [allocateClass,World.fresh,Objects.Heap.allocate,t,p,proto,List.length_append,
      List.length_cons,List.length_nil] using hit
  · exact Objects.Heap.allocate_preserves (Objects.Heap.node_allocate w.heap proto) _

end JsProof.Test262.EvalLexical
