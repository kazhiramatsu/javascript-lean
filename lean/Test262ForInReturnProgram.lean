import Test262ForInReturnRegion

/-!
The only return expressions in this source profile are exact small
integers. Check the call result and final counter using SameValue after
exiting the loop and skipping the remaining function statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Step Cursor step step_iff start unpack)
open ForOf (Scalar Exit)
open ForOf (Fault Region Act Counters CounterEvent sameNat)
open GeneratorMeta (ascii)

structure Program where
  data : Scalar
  place : Place
  value : Nat
  expected : Nat
  visits : Nat
  deriving Lean.ToExpr, DecidableEq

def name := ascii "name"

def initial (v : Scalar) : Heap Counters :=
  ⟨[{prototype := some 1,properties := [(.string name,.fresh (.primitive v.datum))]},{}],{}⟩

def rest : Cursor := {base := some 0,seen := [name],todo := some []}

theorem begins (v : Scalar) : Step (initial v) (start 0) (.emit name rest) :=
  .visible rfl rfl rfl (fun mem => by cases mem) rfl rfl

def Program.execute (p : Program) :=
  run (act p.place (.num p.value)) [] 1 .undef (initial p.data) (start 0)

def Program.output (p : Program) : Outcome Counters :=
  ⟨[name],.leave (.num p.value),after p.place (initial p.data) name⟩

def Program.valid (p : Program) (out : Outcome Counters) : Bool :=
  ForOf.returned p.expected (ForOf.followed out.exit.finish (.raised poison)) &&
    sameNat out.heap.extra.i p.visits

theorem Program.trace (p : Program) :
    Trace (act p.place (.num p.value)) [] 1 .undef (initial p.data) (start 0) p.output :=
  stops (begins p.data) p.place _ _ _

theorem Program.ran (p : Program) : p.execute = some p.output :=
  p.trace.play 0

theorem Program.correct {p : Program} {out} (ran : p.execute = some out)
    (valid : p.valid out = true) :
    Trace (act p.place (.num p.value)) [] 1 .undef (initial p.data) (start 0) out ∧
    out.keys = [name] ∧ out.exit = .leave (.num p.value) ∧
    out.heap.extra = (entered p.place (({} : Counters).put (.text name))).bump ∧
    out.heap.extra.i = 1 ∧
    (Completions.Scalar.num p.value).datum = (Completions.Scalar.num p.expected).datum ∧
    (Completions.Scalar.num 1).datum = (Completions.Scalar.num p.visits).datum := by
  rw [p.ran] at ran
  cases ran
  rw [Program.valid,Bool.and_eq_true] at valid
  have pin : p.output.heap.extra.i = 1 := (post p.place (initial p.data) name).2.2
  refine ⟨p.trace,rfl,rfl,rfl,pin,ForOf.numeric valid.1,?_⟩
  rw [pin] at valid
  exact ForOf.numeric valid.2

end JsProof.Test262.ForInReturn
