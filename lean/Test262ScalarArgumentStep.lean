import Test262ScalarArgumentScope

/-!
Evaluate a single closed argument and record the updated environment and fresh supply. An omitted argument remains distinct from an explicit undefined value. Fresh object and symbol identities are disjoint from all initial slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)
open PrimitiveHome (key)

structure State where
  scope : Scope
  next : Nat
  deriving Repr

def initial (setup : Setup) : State := ⟨setup.scope,0⟩

def State.advance (s : State) : State := {s with next := s.next + 1}
def State.obj (s : State) : ObjectId := 64 + s.next
def State.atom (s : State) : SymbolId := Symbols.firstFree + (s.next + 1)

theorem pristine (s : State) :
    (memory s.scope).node s.obj = none ∧
    (∀ w : Symbols.Constant, w.id ≠ s.atom) ∧ Symbols.firstFree < s.atom := by
  have fresh : Symbols.firstFree < s.atom :=
    Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  refine ⟨?_,fun w => Symbols.fresh_distinct w _ (Nat.le_of_lt fresh),fresh⟩
  unfold State.obj
  rw [Nat.add_comm]
  cases s with
  | mk scope n => cases scope <;> rfl

inductive Arg where
  | missing | primitive (value : Datum) | undefined | discard | immediate
  | script (source : Text) | x | sym
  | symbol (description : Option Text) | make (shape : Shape)
  deriving Repr, Lean.ToExpr

def Arg.compiles : Arg → Bool
  | .script _ | .make .function => true
  | _ => false

def Arg.valid (s : Scope) : Arg → Bool
  | .script text => decide (text = code ∧ s = .empty)
  | .x => decide (s = .hoist ∨ s = .dynamic)
  | .sym => decide (s = .symbol)
  | _ => true

def Arg.result (strict : Bool) (s : State) : Arg → Option V × State
  | .missing => (none,s)
  | .primitive d => (some (.primitive d),s)
  | .undefined | .discard | .x => (some .undef,s)
  | .immediate => (some .undef,s.advance)
  | .script _ => (some .undef,{s with scope := post strict})
  | .sym => (some ScalarArgument.sym,s)
  | .symbol _ => (some (.symbol s.atom),s.advance)
  | .make _ => (some (.object s.obj),s.advance)

inductive Step (strict : Bool) (s : State) : Arg → Option V → State → Prop where
  | missing : Step strict s .missing none s
  | primitive (d : Datum) : Step strict s (.primitive d) (some (.primitive d)) s
  | binding : Read s.scope (key "undefined") .undef → Step strict s .undefined (some .undef) s
  | discard : Step strict s .discard (some .undef) s
  | immediate : Iife strict s.scope s.obj → Step strict s .immediate (some .undef) s.advance
  | script : s.scope = .empty →
      StringEvalVar.Evaluated strict code (memory .empty) (memory (post strict)) →
      Step strict s (.script code) (some .undef) {s with scope := post strict}
  | x : (s.scope = .hoist ∨ s.scope = .dynamic) → Read s.scope xkey .undef →
      Step strict s .x (some .undef) s
  | bound : s.scope = .symbol → Read s.scope skey sym → Step strict s .sym (some sym) s
  | symbol (desc : Option Text) : Symbols.firstFree < s.atom →
      Step strict s (.symbol desc) (some (.symbol s.atom)) s.advance
  | make (k : Shape) : (memory s.scope).node s.obj = none → Made s.obj k →
      Step strict s (.make k) (some (.object s.obj)) s.advance

theorem step (strict : Bool) (ok : a.valid s.scope = true) :
    Step strict s a (a.result strict s).1 (a.result strict s).2 := by
  cases a with
  | missing => exact .missing
  | primitive d => exact .primitive d
  | undefined => exact .binding (undef _)
  | discard => exact .discard
  | immediate => exact .immediate (immediate _ _ _)
  | script text =>
    rw [Arg.valid,decide_eq_true_eq] at ok
    rw [ok.1]
    exact .script ok.2 (direct_x (allow:=fun _ => true) rfl strict).2
  | x =>
    rw [Arg.valid,decide_eq_true_eq] at ok
    exact .x ok (read_x ok)
  | sym =>
    rw [Arg.valid,decide_eq_true_eq] at ok
    exact .bound ok (by rw [ok];exact read_symbol)
  | symbol d => exact .symbol d (pristine s).2.2
  | make k => exact .make k (pristine s).1 (made _ _)

theorem step_iff {a : Arg} {s t : State} :
    Step strict s a v t ↔ a.valid s.scope = true ∧ a.result strict s = (v,t) := by
  constructor
  · intro done
    cases done with
    | script empty _ => exact ⟨decide_eq_true ⟨rfl,empty⟩,rfl⟩
    | x bound _ | bound bound _ => exact ⟨decide_eq_true bound,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  · rintro ⟨valid,result⟩
    have done := step strict valid
    rw [result] at done
    exact done

theorem Step.unique {x : Option V} (p : Step strict s a x t) (q : Step strict s a y u) :
    x = y ∧ t = u := Prod.mk.inj ((step_iff.mp p).2.symm.trans (step_iff.mp q).2)

theorem Step.grows {x : Option V} (p : Step strict s a x t) : s.next ≤ t.next := by
  cases p <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

end JsProof.Test262.ScalarArgument
