import Test262WhileAbruptEffect

/-!
Catching a primitive and excluding a harness error are different handlers. Distinguish an unbound name under typeof from an existing var containing undefined, even though the resulting strings agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileAbrupt
open ForOf (Scalar Fault Exit)
open GeneratorMeta (ascii)

inductive Handler where
  | rethrowTest
  | number (expected : Scalar)
  deriving Lean.ToExpr

def catches (handler : Handler) (fault : Fault) : Exit :=
  match handler,fault with
  | .rethrowTest,.test _ => .raised fault
  | .rethrowTest,_ => .normal (some .undef)
  | .number v,.thrownNumber n =>
    if same (.num n) v then .normal (some .undef) else .raised sentinel
  | .number _,_ => .raised sentinel

/-- The throw following a successful loop is evaluated inside the try.
The catch parameter is local. The observable post-store is unchanged. -/
def afterTry (handler : Handler) (e : Exit) (s : Store) : Exit × Store :=
  match e.finish with
  | .normal _ => (catches handler sentinel,s)
  | .raised fault => (catches handler fault,s)
  | out => (out,s)

theorem preserved (handler : Handler) (e : Exit) (s : Store) :
    (afterTry handler e s).2 = s := by
  unfold afterTry
  cases e.finish <;> rfl

theorem success_sentinel (handler : Handler) (e : Exit) (s : Store) {v}
    (ok : e.finish = .normal v) :
    afterTry handler e s = (.raised sentinel,s) := by
  rw [afterTry,ok]
  cases handler <;> rfl

theorem catch_reference (s : Store) :
    afterTry .rethrowTest (.raised reference) s = (.normal (some .undef),s) := rfl

theorem catch_number (s : Store) (v : Scalar) (n : Nat) :
    afterTry (.number v) (.raised (.thrownNumber n)) s = (.normal (some .undef),s) ↔
      same (.num n) v = true := by
  change ((if same (.num n) v then _ else _),s) = _ ↔ _
  cases same (.num n) v
  · exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

def typeName (x : Option Scalar) : Scalar :=
  .text (ascii (match x with
    | none | some .undef => "undefined"
    | some .null => "object"
    | some (.bool _) => "boolean"
    | some (.text _) => "string"
    | some (.num _) => "number"))

theorem unbound_or_undefined :
    typeName none = typeName (some .undef) ∧
    typeName none = .text (ascii "undefined") :=
  ⟨rfl,rfl⟩

inductive Program where
  | missingName (v expected : Scalar)
  | iife (n : Nat) (dead caught expected : Scalar)
  | pre (n : Nat) (v expected : Scalar)
  | post (guardExpr v expected : Scalar)
  | jump (order : WhileLoop.Order) (a b v after expected expectedType : Scalar)
  deriving Lean.ToExpr

def Program.order : Program → WhileLoop.Order
  | .missingName .. | .post .. => .post
  | .iife .. | .pre .. => .pre
  | .jump order .. => order

def Program.start : Program → Store
  | .iife .. => { before := none }
  | _ => {}

/-- The placeholder continuation for an unresolvable assignment is
parametric. The immediate throw excludes all executions of that command. -/
def Program.code : Program → WhileLoop.Code Store
  | .missingName v _ => ⟨missing,assignment v⟩
  | .iife n v .. => ⟨immediate n,assignment v⟩
  | .pre n v _ => ⟨different n,next (declaration v) unknown⟩
  | .post g v _ => ⟨literal g,next (declaration v) unknown⟩
  | .jump _ a b v w .. => ⟨equal a b,breaking v (tailWrite w)⟩

def Program.Dead : Program → Prop
  | .iife n .. => ∀ b : Command, WhileLoop.Execution .pre ⟨immediate n,b⟩ [] 1
      {before := none} ⟨.test,.raised (.thrownNumber n),invoked {before := none}⟩
  | _ => True

theorem Program.never_called (p : Program) : p.Dead := by
  cases p with
  | iife n a b c => exact fun b => before_every_body n b _
  | _ => trivial

end JsProof.Test262.WhileAbrupt
