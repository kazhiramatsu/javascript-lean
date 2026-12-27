import Test262ArgumentDefaultsSlots

/-!
Lower the body to the existing statement language. For an argument write,
check the own descriptor, length and local bindings after the real heap
transition. The additional checks are evidence, never replacements for a step.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

open DescriptorScripts (Statement)
open ArgumentScripts (advance)

def right (v : Lit) : DescriptorScripts.Expr := .scalar (.constant v)

def KeyRef.expr : KeyRef → DescriptorScripts.Expr
  | .index n => right (.whole false n)
  | .size => right (.text (Assignments.ascii "length"))

def Access.expr : Access → DescriptorScripts.Expr
  | .argument k => .member (.name "arguments") k.expr
  | .localRef x => .name x

def Command.statement : Command → Statement
  | .check lhs expected => .same false lhs.expr (right expected)
  | .set (.localRef x) v => .assign x (right v)
  | .set (.argument k) v => .act (.write (.name "arguments") k.expr (right v))

def slot (m : Frame) (k : Key) : Option Descriptor := do
  let o ← m.heap.node m.id
  o.own k

def Command.checked (m n : Frame) : Command → Bool
  | .set (.argument k) v =>
    decide (n.heap.extra.locals = m.heap.extra.locals ∧
      slot n Assign.lengthKey = slot m Assign.lengthKey ∧
      slot n k.key = some (.fresh (constant v)))
  | _ => true

def execute (strict : Bool) (m : Frame) : List Command → Option Frame
  | [] => some m
  | c :: cs => do
    let n ← advance strict false m c.statement
    guard (c.checked m n)
    execute strict n cs

structure Step (strict : Bool) (m : Frame) (c : Command) (n : Frame) : Prop where
  moved : ArgumentScripts.Transition strict false m c.statement n
  verified : c.checked m n = true

inductive Steps (strict : Bool) : Frame → List Command → Frame → Prop where
  | done (m : Frame) : Steps strict m [] m
  | next : Step strict m c n → Steps strict n cs last → Steps strict m (c::cs) last

theorem executed {strict m cs last} (ok : execute strict m cs = some last) :
    Steps strict m cs last := by
  induction cs generalizing m with
  | nil => cases ok; exact .done _
  | cons c cs ih =>
    rw [execute] at ok
    obtain ⟨n,moved,rest⟩ := Defaults.splitBind ok
    obtain ⟨_,checked,tail⟩ := Defaults.splitBind rest
    exact .next ⟨ArgumentScripts.advance_iff.mp moved,allowed checked⟩ (ih tail)

theorem Steps.machine {strict m cs last} (ok : Steps strict m cs last) :
    ArgumentScripts.Steps strict false m (cs.map Command.statement) last := by
  induction ok with
  | done => exact .done _
  | next step _ ih => exact .next step.moved ih

theorem Steps.unmapped {strict m cs last} (ok : Steps strict m cs last)
    (independent : m.links = []) : last.links = [] := by
  cases found : last.links with
  | nil => rfl
  | cons l ls =>
    have inLast : l ∈ last.links := by rw [found]; exact .head _
    have lost : l ∉ m.links := by rw [independent]; exact List.not_mem_nil
    exact False.elim (ok.machine.no_relink lost inLast)

theorem ordinary {strict m cmd n}
    (step : ArgumentScripts.Transition strict false m cmd n) (none : m.links = []) :
    DescriptorScripts.Acts strict false m.heap cmd n.heap := by
  obtain ⟨a,b,o,done,forward,_,back,_⟩ := step
  rw [none] at forward back
  have identity : ArgumentScripts.propagate m.id a [] cmd = some a := by cases cmd <;> rfl
  rw [identity] at forward
  cases forward
  have fixed {s t ls} (refresh : ArgumentScripts.Refreshed o s [] t ls) : t = s := by
    cases refresh; rfl
  rw [fixed back]
  exact done
end JsProof.Test262.ArgumentDefaults
