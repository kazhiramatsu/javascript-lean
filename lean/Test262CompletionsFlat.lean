import Test262CompletionsSequence

/-!
Declarations evaluate to a normal empty completion. Empty statements
behave identically on the value slot. Hoistable function declarations
install their bindings during instantiation. A lexical class binding
is created uninitialized and receives its value upon evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open GeneratorMeta (unpack)

inductive Storage where
  | variable | immutable | mutable
  deriving DecidableEq

def Storage.lexical : Storage → Bool
  | .variable => false
  | _ => true

structure Binding where
  name : String
  initial : Option Scalar
  deriving DecidableEq

inductive Last where
  | blanks (additional : Nat)
  | bindings (storage : Storage) (items : List Binding)
  | factory (kind : Flavor) (name : String)
  deriving DecidableEq

structure Flat where
  prior : Option Scalar
  tail : Last
  deriving DecidableEq

def Last.lexical : Last → Bool
  | .factory .classExpr _ => true
  | .bindings k _ => k.lexical
  | _ => false

def reserveAll (lexical : Bool) (s : State) : List Binding → Option State
  | [] => some s
  | b :: bs => do reserveAll lexical (← s.reserve b.name lexical) bs

/-- An uninitialized var declaration performs no write at runtime.
A let declaration without an explicit initializer installs undefined. -/
def bindValue (style : Storage) (s : State) (b : Binding) : Option State :=
  match style,b.initial with
  | .immutable,none => none
  | .mutable,none => s.write b.name .undef
  | .variable,none => some s
  | _,some v => s.write b.name v

def initializeAll (k : Storage) (s : State) : List Binding → Option State
  | [] => some s
  | b :: bs => do initializeAll k (← bindValue k s b) bs

def reserveDeclaration (d : Last) (s : State) : Option State :=
  match d with
  | .blanks _ => some s
  | .bindings k xs => reserveAll k.lexical s xs
  | .factory .classExpr x => s.reserve x true
  | .factory k x => some (s.declare x k)

def evaluateDeclaration (d : Last) (s : State) : Option State :=
  match d with
  | .blanks _ => some s
  | .bindings k xs => initializeAll k s xs
  | .factory .classExpr x => some (s.declare x .classExpr)
  | .factory .. => some s

def Flat.eval (p : Flat) : Action := fun s => do
  let ready ← reserveDeclaration p.tail s
  let first : Completion := ⟨.normal,p.prior⟩
  let final ← evaluateDeclaration p.tail ready
  return (append first empty,final)

theorem Flat.completion {p : Flat} {s c t} (ok : p.eval s = some (c,t)) :
    c = ⟨.normal,p.prior⟩ ∧ ∃ ready,
      reserveDeclaration p.tail s = some ready ∧ evaluateDeclaration p.tail ready = some t := by
  rw [Flat.eval] at ok
  obtain ⟨ready,reserve,ok⟩ := unpack ok
  obtain ⟨u,body,ok⟩ := unpack ok
  cases ok
  exact ⟨append_empty _,ready,reserve,body⟩

theorem Flat.result {p : Flat} {s c t} (ok : p.eval s = some (c,t)) :
    c.asValue = p.prior.getD .undef := by
  rw [(Flat.completion ok).1]
  rfl

theorem hoisted (s : State) (p : Option Scalar) (x : String) (k : Flavor)
    (hoist : k ≠ .classExpr) :
    reserveDeclaration (.factory k x) s = some (s.declare x k) ∧
    (Flat.mk p (.factory k x)).eval s = some (⟨.normal,p⟩,s.declare x k) ∧
    lookup x (s.declare x k).env = some (.closure k s.serial) := by
  cases k <;> first | contradiction | exact ⟨rfl,rfl,(declared _ _ _).1⟩

theorem class_timing (p : Option Scalar) (x : String) (n : Nat) :
    let s : State := {serial := n}
    let ready : State := ⟨[(x,.uninitialized)],n,[.reserve x .uninitialized]⟩
    reserveDeclaration (.factory .classExpr x) s = some ready ∧
    (Flat.mk p (.factory .classExpr x)).eval s =
      some (⟨.normal,p⟩,ready.declare x .classExpr) ∧
    lookup x (ready.declare x .classExpr).env = some (.closure .classExpr n) :=
  ⟨rfl,rfl,(declared _ _ _).1⟩

theorem bare_var (s : State) (x : String) :
    bindValue .variable s ⟨x,none⟩ = some s := rfl

theorem bare_let {s t : State} (x : String)
    (ok : bindValue .mutable s ⟨x,none⟩ = some t) :
    t.read x = some .undef := (write_read ok).1

end JsProof.Test262.Completions
