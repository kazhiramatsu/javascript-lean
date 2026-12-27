import Test262AsyncEvalDefaultInner

/-!
Sloppy FunctionDeclarationInstantiation with one default parameter. All formals are reserved before any initializer. Only preceding ordinary parameters have received undefined. The arrow form has no own arguments object. Isolated strict eval is excluded from the error profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open AsyncEvalParams (Frame Slot reserve install assignSlot initialized_names reserved_names)
open Values (Text)

inductive Form where
  | declaration | expression (named : Bool) | method | arrow
  deriving Lean.ToExpr, DecidableEq

structure Callable where
  form : Form
  asyn : Bool
  generator : Bool
  before : List String
  current : String
  later : List String
  text : Text
  deriving Lean.ToExpr

def Callable.promise (f : Callable) := f.asyn && !f.generator

def Callable.names (f : Callable) := f.before ++ (f.current :: f.later)

def fillSlots : List String → Frame → Frame
  | [],slots => slots
  | x :: more,slots => fillSlots more (assignSlot x slots)

def Callable.initial (f : Callable) : Frame :=
  if f.form = .arrow then reserve f.names else install f.names .empty

def Callable.frame (f : Callable) := fillSlots f.before f.initial

def Callable.interval (f : Callable) : ScopeEval.Interval := [[],f.frame.map Prod.fst]

def place (f : Callable) (x : String) := ScopeEval.instantiate false f.interval x

theorem names_stable (xs : List String) (slots : Frame) :
    (fillSlots xs slots).map Prod.fst = slots.map Prod.fst := by
  induction xs generalizing slots with
  | nil => rfl
  | cons x more ih => rw [fillSlots,ih,initialized_names]

theorem present_iff (f : Callable) {x : String} (ok : x ≠ "arguments") :
    x ∈ f.frame.map Prod.fst ↔ x ∈ f.names := by
  rw [Callable.frame,names_stable,Callable.initial]
  split
  · rw [reserved_names]
  · unfold install
    split
    · rw [List.map_cons,List.mem_cons,reserved_names]
      exact ⟨fun h => h.resolve_left ok,fun h => .inr h⟩
    · rw [reserved_names]

theorem clash_iff (f : Callable) {x : String} (ok : x ≠ "arguments") :
    ScopeEval.Clash x f.interval ↔ x ∈ f.names := by
  rw [← present_iff f ok]
  constructor
  · intro h
    cases h with
    | here bad => cases bad
    | outer step =>
      cases step with
      | here hit => exact hit
      | outer bad => cases bad
  · exact fun hit => .outer (.here hit)

theorem error_iff (f : Callable) {x : String} (ok : x ≠ "arguments") :
    place f x = .syntaxError ↔ x ∈ f.names := by
  rw [← clash_iff f ok,← ScopeEval.clash_iff,place,ScopeEval.instantiate]
  cases ScopeEval.clashes x f.interval <;> decide

theorem current_collision (f : Callable) (ok : f.current ≠ "arguments") :
    place f f.current = .syntaxError :=
  (error_iff f ok).mpr (List.mem_append_right _ (.head _))

theorem later_collision (f : Callable) {x : String} (ok : x ≠ "arguments") (h : x ∈ f.later) :
    place f x = .syntaxError :=
  (error_iff f ok).mpr (List.mem_append_right _ (.tail _ h))

theorem earlier_collision (f : Callable) {x : String} (ok : x ≠ "arguments") (h : x ∈ f.before) :
    place f x = .syntaxError :=
  (error_iff f ok).mpr (List.mem_append_left _ h)

theorem immediate_ordinary (f : Callable) (h : f.asyn = false) : f.promise = false := by
  rw [Callable.promise,h]; rfl

theorem immediate_generator (f : Callable) (h : f.generator = true) : f.promise = false := by
  rw [Callable.promise,h]; cases f.asyn <;> rfl

theorem strict_isolated (f : Callable) (x : String) :
    ScopeEval.instantiate true f.interval x = .isolated := rfl

end JsProof.Test262.AsyncEvalDefault
