import Test262StringCoercionScope
import Test262StringCastState

/-! Instantiate the trailing uninitialized var, run declarations once
and optionally transfer the intrinsic. Each subsequent guard evaluates
one independent call in the previous guard's final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringLoan
open Objects
open StringScripts (World)
open StringMethodLoan (Site)
open StringCoercion (Frame Call)
open Values (Datum)

structure Setup where
  hoist : Option String
  declarations : List StringCoercion.Decl
  target : Option StringCalls.Target
  deriving Lean.ToExpr

def hoisted (h : World) : Option String → World
  | none => h
  | some key => StringCalls.remember key .undef h

theorem instantiated (h : World) (key : String) :
    (hoisted h (some key)).extra.read key = some .undef :=
  StringCast.read_back ⟨h,[]⟩ key .undef

def setup (site : Site) (h : World) (s : Setup) : Option Frame := do
  let f ← StringCoercion.setup ⟨hoisted h s.hoist,[]⟩ s.declarations
  let t ← StringCoercion.install site f.heap s.target
  return ⟨t,f.methods⟩

def Prepared (site : Site) (h : World) (s : Setup) (out : Frame) :=
  ∃ f, StringCoercion.Prepared ⟨hoisted h s.hoist,[]⟩ s.declarations f ∧
    StringCoercion.Installed site f.heap s.target out.heap ∧ out.methods = f.methods

theorem prepared (hit : setup site h s = some out) : Prepared site h s out := by
  obtain ⟨f,first,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨u,last,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨f,StringCoercion.prepared first,StringCoercion.installed last,rfl⟩

structure Guard where
  call : Call
  expected : Datum
  deriving Lean.ToExpr

structure Program where
  scope : Setup
  first : Guard
  rest : List Guard
  deriving Lean.ToExpr

abbrev Evaluator := Frame → Call → Option (Datum × World)
abbrev Post := Frame → Call → Datum → World → Prop

def guards (eval : Evaluator) (f : Frame) : List Guard → Option World
  | [] => some f.heap
  | g :: gs => do
    let (result,t) ← eval f g.call
    if Harness.strict result g.expected then guards eval ⟨t,f.methods⟩ gs else none

inductive Skipped (post : Post) : Frame → List Guard → World → Prop where
  | done : Skipped post f [] f.heap
  | step : post f g.call d t → Harness.strict d g.expected = true →
      Skipped post ⟨t,f.methods⟩ tail u → Skipped post f (g :: tail) u

variable {eval : Evaluator} {post : Post}
def Correct (ev : Evaluator) (spec : Post) :=
  ∀ {f c d t}, ev f c = some (d,t) → spec f c d t

theorem skipped (law : Correct eval post) (ok : guards eval f gs = some u) :
    Skipped post f gs u := by
  induction gs generalizing f with
  | nil => cases ok;exact .done
  | cons g gs ih =>
    obtain ⟨⟨d,t⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next eq => exact .step (law call) eq (ih rest)
    next => cases rest

def run (site : Site) (h : World) (ev : Evaluator) (p : Program) : Option World := do
  let f ← setup site h p.scope
  guards ev f (p.first :: p.rest)

def Checked (site : Site) (h : World) (spec : Post) (p : Program) :=
  ∃ f u, Prepared site h p.scope f ∧ Skipped spec f (p.first :: p.rest) u

theorem checked (law : Correct eval post) (ok : (run site h eval p).isSome = true) :
    Checked site h post p := by
  cases hit : run site h eval p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨f,start,rest⟩ := Assign.bind_some_iff.mp hit
    exact ⟨f,u,prepared start,skipped law rest⟩

end JsProof.Test262.StringLoan
