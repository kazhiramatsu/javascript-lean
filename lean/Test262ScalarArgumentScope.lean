import Test262ScalarArgumentFresh
import Test262StringEvalVarCall
import Test262SymbolIdentity
import ObjectCallbackFrames

/-!
Script-level var hoisting, the empty function call and direct eval of the single var statement. A strict eval keeps x private. A sloppy eval creates an own configurable property, unlike a Script var. The symbol and undefined bindings are ordinary reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)
open PrimitiveHome (key)
open StringEvalVar (direct start global)
open StringScripts (World getter)

inductive Setup where
  | empty | hoist | symbol
  deriving Repr, Lean.ToExpr

inductive Scope where
  | empty | hoist | symbol | dynamic
  deriving Repr, DecidableEq, Lean.ToExpr

def Setup.scope : Setup → Scope
  | .empty => .empty
  | .hoist => .hoist
  | .symbol => .symbol

def xkey := key "x"
def skey := key "sym"
def sym := Objects.Value.symbol Symbols.firstFree
def plain : TopLevel.Env := ⟨global,[]⟩
def declare (k : Key) (v : V) : TopLevel.Env :=
  ⟨global.put k (TopLevel.varProperty v),[]⟩
def env : Scope → Object
  | .empty => global
  | .hoist => (declare xkey .undef).target
  | .symbol => (declare skey sym).target
  | .dynamic => global.put xkey (.fresh .undef)

def memory : Scope → World
  | .empty => start
  | s => start.setNode 36 (env s)

theorem global_node (s : Scope) : (memory s).node 36 = some (env s) := by
  cases s <;> rfl

theorem hoist (strict : Bool) :
    plain.declare (.script strict) xkey .variable = some (declare xkey .undef) ∧
    (declare xkey .undef).read (.script strict) xkey = some .undef ∧
    (env .hoist).own xkey = some (.data .undef true true false) :=
  ⟨rfl,rfl,rfl⟩

theorem symbol_binding (strict : Bool) :
    plain.declare (.script strict) skey .variable = some (declare skey .undef) ∧
    (declare skey .undef).assign (.script strict) skey sym = some (declare skey sym) ∧
    (declare skey sym).read (.script strict) skey = some sym ∧
    (∀ w : Symbols.Constant, w.id ≠ Symbols.firstFree) :=
  ⟨rfl,rfl,rfl,fun w => Symbols.fresh_distinct w _ (Nat.le_refl _)⟩

def code := ascii "var x"
def post (strict : Bool) : Scope := if strict then .empty else .dynamic

theorem direct_x {allow : StringEvalVar.Permission} (permit : allow code = true) (strict : Bool) :
    direct allow strict code start = some (.undef,memory (post strict)) ∧
      StringEvalVar.Evaluated strict code start (memory (post strict)) := by
  have yes : direct allow strict code start = some (.undef,memory (post strict)) := by
    rw [StringEvalVar.permitted permit]
    cases strict <;> rfl
  exact ⟨yes,(StringEvalVar.evaluated yes).2.2⟩

theorem modes :
    (env (post false)).own xkey = some (.data .undef true true true) ∧
    (env (post true)).own xkey = none ∧ memory (post false) ≠ memory (post true) :=
  ⟨rfl,rfl,(StringEvalVar.contrast (h:=start) (n:="x") (u:=memory .dynamic) rfl).2⟩

def Read (s : Scope) (k : Key) (v : V) :=
  Get getter (memory s) 36 k (.object 36) 2 (.normal v,memory s)

theorem undef (s : Scope) : Read s (key "undefined") .undef := by
  apply get_iff.mpr
  cases s <;> rfl

theorem read_symbol : Read .symbol skey sym := get_iff.mpr rfl

theorem read_x (yes : s = Scope.hoist ∨ s = .dynamic) : Read s xkey .undef := by
  rcases yes with rfl | rfl <;> exact get_iff.mpr rfl

def bareThis (strict : Bool) : V := if strict then .undef else .object 36

def Iife (strict : Bool) (s : Scope) (i : Nat) :=
  Constructors.ArgumentStep i .function (.closure .function i) (i+1) ∧
  ArrayCallback.bindThis (fun _ _ => none) 36 strict (memory s) .undef =
    some (bareThis strict,memory s) ∧
  StringEvalVar.completed none = .undef

theorem immediate (strict : Bool) (s : Scope) (i : Nat) : Iife strict s i := by
  refine ⟨.function,?_,rfl⟩
  cases strict <;> rfl

end JsProof.Test262.ScalarArgument
