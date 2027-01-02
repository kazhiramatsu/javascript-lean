import FlowAnnexClosureCells
import Test262AnnexClosureHistory

/-!
Resolve the reference in the current environment before entering the
body. The callee must be the originally installed closure. The saved
binding is either a separate varBinding property or the direct global
f. A changed numeric alias cannot be used as the callee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexClosure (Cells globals Target environment updated Called preserved)
open AnnexEvalComposition (get get_eq readOwn readOwn_eq)
variable {dest : Target} {s t : Cells}

def globalValue (obj : Object) (name : String) : Code Cells V :=
  (isolate obj (readOwn name)).bind fun out => .done out.1

def variableValue (r : State) (home : Home) : Code Cells V :=
  (isolate r (get home .f)).bind fun out => .done out.1

theorem global_eq (g : Object) (x : String) (s : Cells) :
    effect (globalValue g x) s = (AnnexEval.own g x).map fun v => (v,s) := by
  rw [globalValue,sequence,isolate_eq,readOwn_eq]
  cases AnnexEval.own g x <;> rfl

theorem variable_eq (r : State) (home : Home) (s : Cells) :
    effect (variableValue r home) s = (AnnexEval.get r home .f).map fun v => (v,s) := by
  rw [variableValue,sequence,isolate_eq,get_eq]
  cases AnnexEval.get r home .f <;> rfl

def reference (r : State) (alias : Object) (home : Home) : Target → Code Cells V
  | .original => variableValue r home
  | .initialBV => .read fun s => globalValue (globals s) "initialBV"
  | .saved =>
    match home with
    | .global => variableValue r .global
    | .caller => globalValue alias "varBinding"

theorem reference_eq (p : Closure) (dest : Target) (s : Cells) :
    effect (reference (environment p dest) (preserved p) p.home dest) s =
      (AnnexClosure.reference p s dest).map fun v => (v,s) := by
  cases dest with
  | original => exact variable_eq p.realm p.home s
  | initialBV => exact global_eq (globals s) "initialBV" s
  | saved =>
    dsimp only [reference,AnnexClosure.reference,AnnexClosure.permanent]
    cases p.home with
    | global => exact variable_eq (AnnexClosure.recovered p) .global s
    | caller => exact global_eq (preserved p) "varBinding" s

def call (r : State) (alias : Object) (home : Home) (f assigned : V) (dest : Target) :=
  (reference r alias home dest).bind fun actual =>
    insist (decide (actual = f)) (body r actual assigned)

def invoke (p : Closure) (dest : Target) :=
  call (environment p dest) (preserved p) p.home p.self p.assigned dest

theorem call_iff :
    Trace (invoke p dest) s v t ↔ Called p dest s (v,t) := by
  rw [Trace,trace_iff,invoke,call,sequence,reference_eq]
  constructor
  · cases found : AnnexClosure.reference p s dest with
    | none => exact fun h => nomatch h
    | some actual =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      by_cases eq : actual = p.self
      · subst actual
        rw [decide_eq_true rfl]
        intro done
        have done' : some (p.output,updated p s) = some (v,t) :=
          (body_eq p dest s).symm.trans done
        rw [← Option.some.inj done']
        exact AnnexClosure.call_iff.mp (AnnexClosure.call_post found)
      · rw [decide_eq_false eq]
        exact fun h => nomatch h
  · intro done
    rw [done.reference]
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [decide_eq_true rfl]
    exact trace_iff.mp ((body_iff (dest := dest)).mpr done.invocation)

theorem consumed (p : Closure) (v : V) (t : Cells) :
    ¬ Trace (invoke p .initialBV) (AnnexClosure.settled p) v t :=
  fun h => AnnexClosure.consumed p _ (call_iff.mp h)

end JsProof.Test262.AnnexClosureComposition
