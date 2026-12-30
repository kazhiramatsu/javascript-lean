import Test262CallerPolicyLookup
import ObjectCompoundProperty
import ObjectToDescriptor

/-!
Observable side effects and short circuiting of repeated caller reads. Abnormal completions flow to the enclosing assertion only in scripts that have one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects
open FunctionAccess (Log)

/-- Target property access with the original (null) base. The name does
not affect the exception and no conversion callback can run. -/
def NullRead (h : FunctionAccess.Store) : Prop :=
  ∀ hooks : Compound.Property.Hooks Log,
    Compound.Property.read hooks h (.primitive .null,str "throwTypeError") =
      some (.typeError,h)

theorem null_base (h : FunctionAccess.Store) : NullRead h := by
  intro hooks
  rfl

def Inspect (v : V) : Prop := Properties.truthy v = true

/-- One access for a throw or short circuit. A second access is necessary
for the right side of the guard. These policies are deterministic on an
unchanged stack and always preserve the heap nodes. -/
inductive Reads (policy : Policy) (p : Form) (start : Log) :
    Objects.Completion V → Log → Prop where
  | first : Access policy p start .exception log →
      Reads policy p start .typeError log
  | plain : p.guardOr = false → Access policy p start a log →
      a.completion = .normal v → Reads policy p start (.normal v) log
  | left : p.guardOr = true → Access policy p start a log →
      a.completion = .normal v → Inspect v → Reads policy p start (.normal v) log
  | right : p.guardOr = true → Access policy p start .hidden log →
      Properties.truthy (.primitive .null) = false →
      Access policy p log .hidden done → NullRead (memory policy p done) →
      Reads policy p start .typeError done

def read (pol : Policy) (p : Form) (start : Log) : Objects.Completion V × Log :=
  let log := pol.tick start
  let ans := pol.answer p
  match ans with
  | .hidden =>
    if p.guardOr then (.typeError,pol.tick log) else (ans.completion,log)
  | _ => (ans.completion,log)

theorem observed (pol : Policy) (p : Form) (start : Log) :
    Reads pol p start (read pol p start).1 (read pol p start).2 := by
  have use := access_step pol p start
  have again := access_step pol p (pol.tick start)
  unfold read
  cases step : pol.answer p <;> rw [step] at use again
  · cases g : p.guardOr
    · exact .plain g use rfl
    · exact .right g use rfl again (null_base _)
  · cases g : p.guardOr
    · exact .plain g use rfl
    · exact .left g use rfl rfl
  · exact .first use
  · cases g : p.guardOr
    · exact .plain g use rfl
    · exact .left g use rfl rfl

inductive End where
  | script (answer : Objects.Completion V)
  | assertionFailed
  deriving Repr

def discard (p : Form) : Bool :=
  match p with
  | .wrapper v => !v.returned
  | _ => false

def deliver (p : Form) (result : Objects.Completion V) : End :=
  if p.legacy then
    match result with
    | .normal v =>
      if discard p then .script (.normal (.primitive .undef)) else .script (.normal v)
    | abrupt => .script abrupt
  else
    match result with
    | .typeError => .script (.normal (.primitive .undef))
    | _ => .assertionFailed

def finishScript (pol : Policy) (p : Form) := deliver p (read pol p []).1

def Execution (pol : Policy) (p : Form) (out : End) : Prop :=
  ∃ result log, Reads pol p [] result log ∧ deliver p result = out

theorem execution (pol : Policy) (p : Form) : Execution pol p (finishScript pol p) :=
  ⟨_,_,observed ..,rfl⟩

theorem thrower_first (p : Form) (log : Log) :
    read .thrower p log = (.typeError,Policy.thrower.tick log) := rfl

theorem twice {p : Form} (guarded : p.guardOr = true) (sloppy : p.leaf = .sloppy)
    (log : Log) :
    read .active p log = (.typeError,Policy.active.tick (Policy.active.tick log)) := by
  have ans : Policy.active.answer p = .hidden := by
    rw [Policy.answer,sloppy,Policy.query,guard_hidden guarded];rfl
  unfold read
  rw [ans,guarded]
  rfl

theorem one_or_two {p : Form} (guarded : p.guardOr = true) (log : Log) :
    read .active p log =
    (.typeError,if p.leaf = .sloppy then Policy.active.tick (Policy.active.tick log)
      else Policy.active.tick log) := by
  cases eq : p.leaf with
  | sloppy => exact twice guarded eq log
  | _ => unfold read Policy.answer; rw [eq]; rfl

theorem opaque_fails {p : Form} (guarded : p.guardOr = true) (sloppy : p.leaf = .sloppy) :
    Conceals .opaque ∧ finishScript .opaque p = .assertionFailed := by
  refine ⟨strict_hidden _,?_⟩
  have g : p.legacy = false := by
    cases p <;> first | rfl | cases guarded
  unfold finishScript read Policy.answer
  rw [sloppy]
  unfold deliver
  rw [g]
  rfl

end JsProof.Test262.CallerPolicy
