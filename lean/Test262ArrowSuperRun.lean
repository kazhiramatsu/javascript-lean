import Test262ArrowSuperMethod

/-!
The reference failure occurs only after Construct. Invert that step to
recover a prototype read via newTarget, a fresh allocation, the count increment
and the failed write to this. Connect each source variant to its own trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

theorem after_base {f h u} (ok : Invoked f h (.stopped .bindThis .reference,u)) :
    ∃ callee t i proto v, f.find.plan.lookup h = (.ok callee,t) ∧
      callee = f.find.classes.base.ctor ∧
      Objects.Get plain.calls t f.find.newTarget (key "prototype")
        (.object f.find.newTarget) t.nodes.length (.normal (.object proto),v) ∧
      i = v.nodes.length ∧ v.node i = none ∧ u.node i = some {prototype := some proto} ∧
      Increment v u ∧ binding u = binding v ∧ SuperCalls.bindThis u i = (.error .reference,u) := by
  cases ok with
  | binding found args _ built bound =>
    dsimp only [Constructor.ops,Constructor.plan,SuperCalls.Plan.ops,SuperCalls.Arguments.evaluate]
      at args built bound
    cases args
    obtain ⟨selected,proto,v,read,run⟩ := construct_iff.mp built
    obtain ⟨z,changed,out⟩ := unpack run
    cases Option.some.inj out
    obtain ⟨x,y,start,add,rfl⟩ := incremented changed
    have same : ∀ (t : World) i w, SuperCalls.bindThis t i = (.error .reference,w) → t = w := by
      intro t i w step
      unfold SuperCalls.bindThis at step
      split at step <;> cases step; rfl
    cases same _ _ _ bound
    let o : Object := {prototype := some proto}
    exact ⟨_,_,v.nodes.length,proto,v,found,selected,read,rfl,
      v.allocate_fresh o,v.node_allocate o,⟨x,y,start,add,rfl⟩,count_unchanged _ _,bound⟩

theorem Escaped.twice {g h u} (ok : Escaped g h u) :
    ∃ i t f w v, Invoked g.frame h (.normal i,t) ∧
      binding t = some (.object i) ∧ Published t i f w ∧
      Objects.Get plain.calls w i (key "af") (.object i) w.nodes.length
        (.normal (.object f),v) ∧ Invoked (.arrow g.frame) v (.stopped .bindThis .reference,u) := by
  obtain ⟨i,t,f,w,first,made,v,get,second⟩ := ok
  exact ⟨i,t,f,w,v,first,made.bound,made,get,second⟩

def execute (g : Classes) (h : World) : Form → Option World
  | .rebinding => escaped g h
  | .inConstructor => Method.inside g h
  | .inMethod => Method.viaChild g h
  | .lexical => lexicalCall g h

def Executed (g : Classes) (h u : World) : Form → Prop
  | .rebinding => Escaped g h u
  | .inConstructor =>
    ∃ i t, Invoked g.frame h (.normal i,t) ∧ binding t = some (.object i) ∧ Method.Called g i t u
  | .inMethod =>
    ∃ i t m v, ClassDefault.Creates h (Method.implicitClass g) [] g.child.ctor i t ∧
      Objects.Get plain.calls t i (key "incrementer") (.object i) t.nodes.length
        (.normal (.object m),v) ∧ g.childMethod = some m ∧ Method.Called g i v u
  | .lexical =>
    ∃ i, Invoked (.arrow g.frame) (h.allocate arrow).2 (.normal i,u) ∧
      binding u = some (.object i)

theorem execute_iff {g h f u} : execute g h f = some u ↔ Executed g h u f := by
  cases f with
  | rebinding => exact escaped_iff
  | inConstructor => exact Method.inside_iff
  | inMethod => exact Method.viaChild_iff
  | lexical => exact lexicalCall_iff

def run (f : Form) : Option V := do
  let (g,h) ← setup f
  let t ← execute g h f
  localCount t

structure Program where
  form : Form
  expected : Nat
  message : Option Text
  deriving Repr, Lean.ToExpr

def Effects (p : Program) :=
  ∃ g h t, Built p.form g h ∧ Executed g h t p.form ∧ localCount t = some (num p.expected)

def check (p : Program) := decide (run p.form = some (num p.expected))

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro ok
    obtain ⟨⟨g,h⟩,decl,next⟩ := unpack ok
    obtain ⟨t,ran,result⟩ := unpack next
    exact ⟨g,h,t,setup_iff.mp decl,execute_iff.mp ran,result⟩
  · rintro ⟨g,h,t,decl,ran,result⟩
    exact repack (setup_iff.mpr decl) (repack (execute_iff.mpr ran) result)

end JsProof.Test262.ArrowSuper
