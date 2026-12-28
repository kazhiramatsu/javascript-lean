import Test262CallParameterRest

/-!
A closure is written to the Script only after resolving its destination. Its body reference is resolved afresh when called. A pre-eval probe can therefore see a newly added callee binding without changing either the Script or parameter records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open Values (Text Datum)
open ParameterScope (Store Frame Cell Closure Capture parameters variables globals Target
  Region Resolves invoked_iff Ticket Dispatch dispatched deliver)
open GeneratorMeta (unpack repack ascii)
open Defaults (lookup)

/-- Default formals are uninitialized at entry. The implicit arguments
object is outside the probe vocabulary. Its name still participates in
the declaration conflict check when the function is not an arrow. -/
def seed (early : Bool) (x : Datum) : Activation :=
  {script := [("x",some (.value x)),(firstName early,some (.value .undef)),
                (lastName early,some (.value .undef))],
   params := if early then [("_",none),("__",none)] else [("_",none)]}

def initializer (dst : String) : Capture := ⟨dst,"x"⟩

def saveAt (s : Activation) (body : Bool) (dst : String) : Option Activation := do
  let some .global := s.project.resolve dst (route body) | none
  let t ← (initializer dst).save s.project (route body)
  pure {s with script := t.global}

def initializeSlot (s : Activation) (name dst : String) : Option Activation := do
  let some none := Defaults.lookup name s.params | none
  let t ← saveAt s false dst
  pure {t with params := (name,some ((initializer dst).cell parameters))::t.params}

def before (early : Bool) (x : Datum) : Option Activation :=
  let s := seed early x
  if early then initializeSlot s "_" (firstName early) else some s

def bindEval (s : Activation) (v : Datum) : Activation :=
  let declared := ("x",some (Cell.value Datum.undef))::s.callee
  {s with callee := ("x",some (.value v))::declared}

def installRest (early : Bool) (s : Activation) (v : Datum) :=
  initializeSlot (bindEval s v) (slot early)
    (if early then lastName early else firstName early)

def captureBody (early : Bool) (s : Activation) : Option Activation :=
  if early then some s else saveAt s true (lastName early)

def invoke (s : Activation) (name : String) : Option Datum := do
  let .function f ← s.project.read name globals | none
  f.invoke s.project

theorem save_keeps {s body name t} (ok : saveAt s body name = some t) :
    t.callee = s.callee ∧ t.params = s.params ∧ t.varEnv = s.varEnv ∧
    t.lexical = s.lexical ∧
    t.project.read name globals = some ((initializer name).cell (route body)) := by
  unfold saveAt at ok
  cases whereAt : s.project.resolve name (route body) <;> rw [whereAt] at ok
  · cases ok
  rename_i r
  cases r with
  | «variable» | parameter => cases ok
  | global =>
    obtain ⟨u,saved,ok⟩ := unpack ok
    cases ok
    obtain ⟨r,_,hit,_,rfl⟩ := ParameterScope.assigned saved
    change Resolves s.project name (route body) r at hit
    rw [← ParameterScope.resolve_iff,whereAt] at hit
    cases hit
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    rw [read_global]
    simp only [Activation.project,Store.put,Store.frame,Defaults.lookup,initializer,ite_true]
    rfl

theorem before_eval (x : Datum) :
    ∃ s, before true x = some s ∧ invoke s "probe1" = some x ∧
      s.project.read "x" parameters = some (.value x) ∧
      Defaults.lookup "__" s.params = some none := ⟨_,rfl,rfl,rfl,rfl⟩

theorem added (x v : Datum) :
    ∃ s, before true x = some s ∧
      invoke s "probe1" = some x ∧ invoke (bindEval s v) "probe1" = some v ∧
      (bindEval s v).script = s.script ∧ (bindEval s v).params = s.params :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem pending (x v : Datum) :
    ∃ s t, before false x = some s ∧ installRest false s v = some t ∧
      invoke t "probeParam" = some v ∧ invoke t "probeBody" = none ∧
      t.project.read "x" globals = some (.value x) := ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallParameter
