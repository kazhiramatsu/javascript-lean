import Test262AnnexOverwrite
import Test262LexicalInitCell

/-!
Global declaration instantiation for one modeled name. The declarative record has precedence over the object record, including before initialization. A prior configurable data property is allowed. A non-configurable property or an existing lexical cell causes SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexRealm
open GeneratorMeta (num key str repack unpack)
open AnnexEval (V)
open LexicalInit (Store reserve install initialized)

def name := key "test262Fn"
def lexicalSite := 0
def blockSite := 1

structure Env where
  visible : Objects.Object
  lexical : Store := []

def restricted (o : Objects.Object) : Bool :=
  match o.own name with
  | none => false
  | some d => !d.configurable

theorem restricted_iff (o : Objects.Object) : restricted o = true ↔
    ∃ d, o.own name = some d ∧ d.configurable = false := by
  cases h : o.own name with
  | none =>
    rw [restricted,h]
    constructor
    · intro eq; cases eq
    · rintro ⟨_,eq,_⟩; cases eq
  | some d =>
    rw [restricted,h]
    constructor
    · intro eq
      exact ⟨_,rfl,Bool.not_eq_true' _ |>.mp eq⟩
    · rintro ⟨_,eq,no⟩
      cases eq
      simp only [no,Bool.not_false]

/-- A missing binding and an uninitialized lexical binding both throw,
but for different reasons. Accessor objects are outside this projection. -/
inductive Answer where
  | missing | beforeInit | found (value : V)
  deriving DecidableEq

def resolve (s : Env) : Option Answer :=
  match LexicalInit.lookup lexicalSite s.lexical with
  | some ⟨_,.tdz⟩ => some .beforeInit
  | some ⟨_,.initialized v⟩ => some (.found v)
  | none =>
    match s.visible.own name with
    | none => some .missing
    | some (.data v ..) => some (.found v)
    | some (.accessor ..) => none

def canDeclare (s : Env) : Bool :=
  (LexicalInit.lookup lexicalSite s.lexical).isNone && !restricted s.visible

def reserveGlobal (s : Env) := {s with lexical := reserve lexicalSite false s.lexical}
def boundGlobal (s : Env) (v) := {s with lexical := initialized lexicalSite false v (reserveGlobal s).lexical}

inductive Completion where
  | syntax
  | ok (after : Env)

def evaluate (s : Env) (v : V) : Option Completion := do
  if canDeclare s then
    let cells ← install lexicalSite v (reserveGlobal s).lexical
    pure (.ok {s with lexical := cells})
  else pure .syntax

theorem reserved (s) : resolve (reserveGlobal s) = some .beforeInit := rfl

theorem shadowed (s v) :
    resolve (boundGlobal s v) = some (.found v) ∧
    (boundGlobal s v).visible = s.visible ∧
    canDeclare (boundGlobal s v) = false := ⟨rfl,rfl,rfl⟩

theorem execute (s v) :
    evaluate s v = some (if canDeclare s then .ok (boundGlobal s v) else .syntax) := by
  rw [evaluate]
  cases h : canDeclare s <;> rfl

theorem allowed (s v t) : evaluate s v = some (.ok t) ↔
    LexicalInit.lookup lexicalSite s.lexical = none ∧ restricted s.visible = false ∧
      t = boundGlobal s v := by
  rw [execute,canDeclare]
  cases h : LexicalInit.lookup lexicalSite s.lexical <;> cases r : restricted s.visible <;>
    simp only [Option.isNone, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false,Option.some.injEq,Completion.ok.injEq,
      reduceCtorEq, true_and,false_and]
  exact eq_comm

theorem blocked (s v) : evaluate s v = some .syntax ↔
    (∃ old, LexicalInit.lookup lexicalSite s.lexical = some old) ∨ restricted s.visible = true := by
  rw [execute,canDeclare]
  cases h : LexicalInit.lookup lexicalSite s.lexical with
  | some old => exact ⟨fun _ => .inl ⟨old,rfl⟩,fun _ => rfl⟩
  | none =>
    cases r : restricted s.visible with
    | true => exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
    | false =>
      constructor
      · intro impossible; cases impossible
      · rintro (⟨_,eq⟩ | eq) <;> cases eq

end JsProof.Test262.AnnexRealm
