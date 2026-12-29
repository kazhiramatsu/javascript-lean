import Test262GeneratorFormalFlow

/-!
Only the expression clients inspect the function name and request
a second result. The declaration client stops after its first value.
The regular heap and the suspended activation are threaded together.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorFormal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii generatorBase prototypeObject fn link data_get intrinsicHeap)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)

structure Program where
  site : Site
  input : Nat
  increment : Option Nat
  title : Option Text
  expected : Nat
  done : Option Bool
  deriving Repr, Lean.ToExpr

def Program.formal (p : Program) : Formal :=
  ⟨p.site.parameter,.ofNat p.input,p.increment.map Number.ofNat,p.site != .declaration⟩

def nameMatches (b : Binding) : Option Text → Bool
  | none => true
  | some s => decide (data b.heap b.id (key "name") = some (.primitive (.text s)))

def last (it : ObjectId) (s : State) : Option Bool → Bool
  | none => true
  | some b =>
    match next it s with
    | none => false
    | some (i,t) => decide (data t.store i (key "done") = some (flag b))

def check (p : Program) : Option Bool := do
  let b ← define p.site
  guard (nameMatches b p.title)
  let (it,h) ← iterator b
  let (i,t) ← next it ⟨.start (compile p.formal),h⟩
  guard (decide (data t.store i (key "value") = some (num p.expected)))
  return last it t p.done

def verify (p : Program) := decide (check p = some true)

def After (it : ObjectId) (s : State) : Option Bool → Prop
  | none => True
  | some b => ∃ i t, Stepped it s i t ∧ ∀ call,
    Get call t.store i (key "done") (.object i) 12 (.normal (flag b),t.store)

def Matched (b : Binding) : Option Text → Prop
  | none => True
  | some n => ∀ call, Get call b.heap b.id (key "name") (.object b.id) 12
    (.normal (.primitive (.text n)),b.heap)

def Passed (p : Program) :=
  ∃ b it h i t, define p.site = some b ∧ Matched b p.title ∧ iterator b = some (it,h) ∧
    Stepped it ⟨.start (compile p.formal),h⟩ i t ∧
    (∀ call, Get call t.store i (key "value") (.object i) 12 (.normal (num p.expected),t.store)) ∧
    After it t p.done

theorem after {it s b} (ok : last it s b = true) : After it s b := by
  cases b with
  | none => trivial
  | some v =>
    rw [last] at ok
    cases hit : next it s with
    | none => rw [hit] at ok;cases ok
    | some p =>
      obtain ⟨i,t⟩ := p
      rw [hit] at ok
      exact ⟨_,_,stepped hit,read (of_decide_eq_true ok)⟩

theorem matched {b name} (ok : nameMatches b name = true) : Matched b name := by
  cases name with
  | none => trivial
  | some n => exact read (of_decide_eq_true ok)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  obtain ⟨_,defn,ok⟩ := unpack ok
  obtain ⟨_,name,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,created,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,called,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  exact ⟨_,_,_,_,_,defn,matched (guarded name),created,stepped called,
    read (of_decide_eq_true (guarded seen)),after (Option.some.inj ok)⟩
end JsProof.Test262.GeneratorFormal
