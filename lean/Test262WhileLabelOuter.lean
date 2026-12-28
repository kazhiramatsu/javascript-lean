import Test262WhileLabelInner

/-!
An inner or unlabelled break permits the last outer declaration to run. A break targeting do_out propagates through the inner statement and prevents that write. Pre-test loops also have an explicit first-statement break on re-entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLabel
open WhileLoop (Order Code Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open ClassicForLabel (Target discharge)
open JsProof.Values (Text)

structure Nest where
  order : Order
  left : Nat
  right : Nat
  before : Text
  inside : Inner
  after : Text
  negateLast : Bool
  deriving Lean.ToExpr

def Nest.condition (p : Nest) :=
  Harness.strict (.number (.ofNat p.left)) (.number (.ofNat p.right))

def Nest.start (p : Nest) (s : Store) := put s .outerBefore (.text p.before)
def Nest.mid (p : Nest) (s : Store) := p.inside.written (p.start s)
def Nest.endState (p : Nest) (s : Store) := put (p.mid s) .outerAfter (.text p.after)

def Nest.begin (p : Nest) (s : Store) : Exit × Store :=
  match p.order with
  | .pre => if s.a.test then (.stop none (some .undef),s) else (.normal (some .undef),s)
  | .post => (.normal none,s)

def Nest.body (p : Nest) (s : Store) :=
  sequence (p.begin s) fun t =>
    sequence (declare .outerBefore p.before t) fun u =>
      sequence (p.inside.finish p.order u) (declare .outerAfter p.after)

def Nest.code (p : Nest) : Code Store :=
  ⟨fun s => (.ok (.primitive (.flag p.condition)),s),p.body⟩

def Nest.ready (p : Nest) : Prop :=
  p.order = .pre → p.inside.condition.test = true

theorem Nest.first (p : Nest) {s : Store}
    (no : s.a.test = false) (ok : p.ready) :
    p.body s =
    (if p.inside.target = .outer then
       (.stop (some "do_out") (some .undef),p.mid s)
     else (.normal (some .undef),p.endState s)) := by
  have start : p.begin s = (.normal (if p.order = .pre then some .undef else none),s) := by
    unfold begin
    cases p.order <;> simp only [no,Bool.false_eq_true,↓reduceIte] <;> rfl
  have h : p.inside.finish p.order (p.start s) = _ :=
    p.inside.effect p.order (p.start s) ok
  rw [body,start]
  unfold Nest.start at h
  simp only [sequence,declare,h]
  cases eq : p.inside.target <;> rfl

theorem Nest.further (p : Nest) {s : Store} (pre : p.order = .pre)
    (yes : s.a.test = true) :
    p.body s = (.stop none (some .undef),s) := by
  rw [body,begin,pre,yes]
  rfl

theorem Nest.outer_break (p : Nest) {s : Store} (no : s.a.test = false) (ok : p.ready)
    (enter : p.order = .pre → p.condition = true)
    (target : p.inside.target = .outer) :
    Execution p.order p.code ["do_out"] (tests p.order 0) s
      ⟨.body,.stop (some "do_out") (some .undef),p.mid s⟩ := by
  have body := p.first no ok
  rw [ite_eq_left target] at body
  have post : Execution .post p.code ["do_out"] 0 s
      ⟨.body,.stop (some "do_out") (some .undef),p.mid s⟩ :=
    WhileLoop.post_exit (e := .stop (some "do_out") (some .undef)) body rfl
  cases h : p.order with
  | post => exact post
  | pre =>
    have guardResult : p.code.test s = (.ok (.primitive (.flag true)),s) := by
      rw [code,enter h]
    exact (WhileLoop.shifted guardResult rfl).mpr post

theorem Nest.local_post (p : Nest) {s : Store} (no : s.a.test = false)
    (post : p.order = .post) (stop : p.condition = false) (target : p.inside.target ≠ .outer) :
    Execution .post p.code ["do_out"] 1 s
      ⟨.test,.normal (some .undef),p.endState s⟩ := by
  have ok : p.ready := fun h => by rw [post] at h;cases h
  have body := p.first no ok
  rw [ite_eq_right target] at body
  have test : p.code.test (p.endState s) = (.ok (.primitive (.flag false)),p.endState s) := by
    rw [code,stop]
  exact WhileLoop.post_test (e := .normal (some .undef)) body rfl test rfl

theorem Nest.local_pre (p : Nest) {s : Store}
    (no : s.a.test = false) (ok : p.ready) (pre : p.order = .pre)
    (yes : p.condition = true) (target : p.inside.target ≠ .outer)
    (live : (Completions.Scalar.text p.before).test = true) :
    Execution .pre p.code ["do_out"] 2 s
      ⟨.body,.stop none (some .undef),p.endState s⟩ := by
  have body := p.first no ok
  rw [ite_eq_right target] at body
  have test (t : Store) : p.code.test t = (.ok (.primitive (.flag true)),t) := by rw [code,yes]
  have last := p.further (s := p.endState s) pre live
  exact ⟨_,.before,.next (.loop (e := .normal (some .undef)) (u := p.endState s)
    (w := p.endState s) (z := p.endState s) (test s) rfl body rfl rfl rfl)
    (.next (.stop (e := .stop none (some .undef)) (test (p.endState s)) rfl last rfl) .done)⟩

end JsProof.Test262.WhileLabel
