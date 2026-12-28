import Test262EvalLexicalCell

/-!
Reserve before typeof and initialize once. Leaving eval restores the outer binding chain. Earlier addresses retain their values. A successful lexical declaration yields an empty completion, filled by the preceding directive when present.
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

def initializer (d : Declaration) (s : State) : V × State :=
  match d.kind with
  | .mutable none => (.undef,s)
  | .mutable (some n) => (num n,s)
  | .constant => (.primitive .null,s)
  | .classDecl =>
    let (c,h) := allocateClass s.realm.functions d.name
    (c,{s with realm := {s.realm with functions := h}})

theorem initializer_cells (s d) :
    (initializer d s).2.memory = s.memory ∧ (initializer d s).2.active = s.active ∧
    (initializer d s).2.next = s.next := by
  obtain ⟨name,kind⟩ := d
  cases kind with
  | mutable value => cases value <;> exact ⟨rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

def boundValue (s : State) (d : Declaration) :=
  (initializer d (enter s d)).1

def initializedState (s : State) (d : Declaration) : State :=
  let v := boundValue s d
  {(initializer d (enter s d)).2 with
    memory := initialized s.next d.kind.fixed v (enter s d).memory}

def establish (s : State) (d : Declaration) : Option State := do
  let (v,t) := initializer d (enter s d)
  let cells ← install s.next v t.memory
  pure {t with memory := cells}

theorem establishes (s d) : establish s d = some (initializedState s d) := by
  have mem := (initializer_cells (enter s d) d).1
  have done : install s.next (boundValue s d) (initializer d (enter s d)).2.memory =
      some (initialized s.next d.kind.fixed (boundValue s d) (enter s d).memory) := by
    rw [mem]
    exact (LexicalInit.once _ _ _ .undef _).1
  exact repack done rfl

theorem new_binding (s : State) (d : Declaration) (strict : Bool) :
    observe (initializedState s d) strict false d.name =
      some (.normal (boundValue s d),initializedState s d) ∧
    install s.next .undef (initializedState s d).memory = none := by
  have chosen : AsyncNamedScope.get (select d.name (initializedState s d).active) = some s.next := by
    change AsyncNamedScope.get (select d.name (initializer d (enter s d)).2.active) = _
    rw [(initializer_cells _ _).2.1,(shadows s d).1]
    rfl
  have ready : LexicalInit.lookup s.next (initializedState s d).memory =
      some ⟨d.kind.fixed,.initialized (boundValue s d)⟩ := LexicalInit.own ..
  exact ⟨repack (LexicalInit.ready chosen ready strict) rfl,(LexicalInit.once _ _ _ _ _).2⟩

theorem restore (s : State) (d : Declaration) :
    (leave s (initializedState s d)).active = s.active ∧
    (leave s (initializedState s d)).next = s.next + 1 ∧
    ∀ i, i < s.next → LexicalInit.lookup i (leave s (initializedState s d)).memory =
      LexicalInit.lookup i s.memory := by
  refine ⟨rfl,(initializer_cells (enter s d) d).2.2,?_⟩
  intro i lt
  have ne : i ≠ s.next := Nat.ne_of_lt lt
  exact (LexicalInit.other ne _ _).trans (LexicalInit.other ne _ _)

structure Body where
  directive : Bool
  early : Bool
  decl : Declaration
  deriving Lean.ToExpr,DecidableEq

def raw (d : Bool) : EvalResult.Completion :=
  if d then .normal (str "use strict") else .empty

def evaluate (_direct strict : Bool) (p : Body) (s : State) :
    Option (EvalResult.Completion × State) := do
  if p.early then
    let (c,t) ← observe (enter s p.decl) strict true p.decl.name
    pure (c,leave s t)
  else pure (raw p.directive,leave s (← establish s p.decl))

theorem normal (caller strict directive s d) :
    evaluate caller strict ⟨directive,false,d⟩ s =
      some (raw directive,leave s (initializedState s d)) :=
  repack (establishes s d) rfl

theorem early (caller strict directive s d) :
    evaluate caller strict ⟨directive,true,d⟩ s =
      some ((fail (enter s d)).1,leave s (fail (enter s d)).2) ∧
      (leave s (fail (enter s d)).2).memory = reserve s.next d.kind.fixed s.memory := by
  exact ⟨repack (typeOf_tdz s d strict) rfl,rfl⟩

theorem older (s : State) (d : Declaration) (name : String) (strict : Bool)
    {i fixed value} (small : i < s.next)
    (resolved : AsyncNamedScope.get (select name s.active) = some i)
    (ready : LexicalInit.lookup i s.memory = some ⟨fixed,.initialized value⟩) :
    let t := leave s (initializedState s d)
    observe t strict false name = some (.normal value,t) := by
  intro t
  have unchanged : LexicalInit.lookup i t.memory = some ⟨fixed,.initialized value⟩ :=
    ((restore s d).2.2 i small).trans ready
  exact repack (LexicalInit.ready resolved unchanged strict) rfl

end JsProof.Test262.EvalLexical
