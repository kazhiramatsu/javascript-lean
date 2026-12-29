import Test262ThisDynamicCode

/-!
The direct evaluator uses the surrounding this binding. Its indirect counterpart starts at the Script global binding. A dynamically created function is called as an ordinary function with undefined supplied. Calling an existing sibling through any of these evaluation contexts preserves its own strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisDynamic
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame Site Reader)
open ThisNest (bare classified)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

structure Context where
  strict : Bool
  receiver : V

def enter (strict : Bool) (site : Site) : Context :=
  ⟨(site.mode strict).getD strict,site.self strict⟩

theorem entered (strict : Bool) (site : Site) (h : Store) :
    ThisForward.origin strict site h = some ((enter strict site).receiver,h) :=
  ThisForward.entered ..

def context (outer : Context) (force : Bool) : Origin → Context
  | .direct => ⟨outer.strict || force,outer.receiver⟩
  | .alias => ⟨force,root⟩
  | .maker _ => ⟨force,bare force⟩

theorem direct (outer : Context) (force : Bool) :
    (context outer force .direct).receiver = outer.receiver ∧
    ((context outer force .direct).strict = true ↔
      outer.strict = true ∨ force = true) := ⟨rfl,Bool.or_eq_true .. |>.to_iff⟩

theorem indirect (outer : Context) (force : Bool) :
    (context outer force .alias).receiver = root ∧
    (context outer force .alias).strict = force := ⟨rfl,rfl⟩

theorem made (outer : Context) (force construct : Bool) (h : Store) :
    let e := context outer force (.maker construct)
    e.strict = force ∧ Frame e.strict h .undef e.receiver h ∧
    (classified e.receiver = str "undefined" ↔ force = true) :=
  ⟨rfl,(ThisNest.entered force h).2,by
    change classified (bare force) = _ ↔ _
    rw [ThisNest.tag]
    cases force
    · exact ⟨fun h => (by cases h),fun h => nomatch h⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩⟩

/-- The lexical reference f is unshadowed. Both a Script declaration
and a successful ordinary property assignment publish that binding.
A global IdentifierReference supplies undefined to the bare call. -/
structure Target where
  property : Bool
  force : Bool
  different : Bool
  deriving Lean.ToExpr

def Target.mode (script : Bool) (f : Target) := script || f.force

def Target.receiver (script : Bool) (f : Target) := bare (f.mode script)

def Target.answer (script : Bool) (f : Target) : V :=
  let test := GeneratorMeta.strict (f.receiver script) .undef
  flag (if f.different then !test else test)

theorem Target.correct (f : Target) (script : Bool) (h : Store) :
    Frame (f.mode script) h .undef (f.receiver script) h ∧
    ThisForward.Return.eval (ThisForward.setup .empty) (f.receiver script)
      (.compare f.different .undef) = some (f.answer script) ∧
    (f.answer script = flag true ↔ f.mode script ≠ f.different) := by
  refine ⟨(ThisNest.entered ..).2,rfl,?_⟩
  dsimp only [Target.answer,Target.receiver]
  cases (f.mode script) <;> cases f.different <;>
    first | exact ⟨fun _ => by decide, fun _ => rfl⟩
          | exact ⟨fun eq => (by cases eq),fun no => False.elim (no rfl)⟩

def evaluate (strict : Bool) (target : Option Target) (here : Context) : Query → Option V
  | .self => some here.receiver
  | .tag => some (classified here.receiver)
  | .invoke => target.map (fun f => f.answer strict)

theorem caller_independent (strict : Bool) (f : Target) (a b : Context) :
    evaluate strict (some f) a .invoke = evaluate strict (some f) b .invoke ∧
    (evaluate strict (some f) a .invoke = some (flag true) ↔ f.mode strict ≠ f.different) :=
  ⟨rfl,⟨fun eq => (f.correct strict initial).2.2.mp (Option.some.inj eq),
    fun ne => congrArg some ((f.correct strict initial).2.2.mpr ne)⟩⟩

end JsProof.Test262.ThisDynamic
