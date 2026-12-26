import DescentSource
import Correspondence

/-!
Optional simulation into the existing M1 expression machine. Only this
module needs that machine. Its program is assembled explicitly and need
not satisfy the acyclic discipline of the M1 certification frontend.
Arbitrary M1 formula fields are threaded through the simulation. They
are never consulted by either execution.

The synthetic function and variable positions in the lowered program
are diagnostic metadata. The source parser validates the original names.
The translating map preserves every transition and lets the M1 machine
record its own call history.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent.M1

def value : Value → JsProof.Value
  | .big n => .big n
  | .flag b => .boolean b

def binary : Binary → JsProof.Op
  | .arithmetic .add => .add
  | .arithmetic .sub => .sub
  | .arithmetic .mul => .mul
  | .strictEqual => .eq

structure Target where
  source : Source.Declaration
  pre : JsProof.Formula
  post : JsProof.Post

namespace Target

def scheme (t : Target) := t.source.scheme

def lower (t : Target) : Expr → JsProof.Expr
  | .argument => .var t.source.parameter 0
  | .literal n => .lit (.big n)
  | .binary op a b => .bin (binary op) (t.lower a) (t.lower b)
  | .condition c a b => .cond (t.lower c) (t.lower a) (t.lower b)
  | .recursive a => .call t.source.name 0 [t.lower a]

def function (t : Target) : JsProof.Function where
  name := t.source.name
  offset := 0
  exported := t.source.exported
  params := [t.source.parameter]
  body := t.lower t.scheme.body
  domain := [.bigint]
  pre := t.pre
  post := t.post

def program (t : Target) : JsProof.Program := [t.function]

def env (t : Target) (x : Int) : JsProof.Env := [(t.source.parameter, .big x)]

def initial (t : Target) (x : Int) : JsProof.State := JsProof.start t.function [.big x]

theorem lookup (t : Target) : JsProof.lookup t.program t.source.name = some t.function := by
  apply List.find?_cons_of_pos
  exact decide_eq_true rfl

theorem argument (t : Target) (n : Int) :
    (t.env n).lookup t.source.parameter = some (.big n) := by
  rw [env, List.lookup_cons, show (t.source.parameter == t.source.parameter) = true
    from decide_eq_true rfl]

end Target

private theorem strict (op : Binary) : (binary op).strict = true := by
  cases op with
  | strictEqual => rfl
  | arithmetic op => cases op <;> rfl

theorem arithmetic {op a b c} (h : Arithmetic op a b c) :
    JsProof.Arithmetic (binary op) (value a) (value b) (.ret (value c)) := by
  cases h with
  | add => exact .add
  | sub => exact .sub
  | mul => exact .mul
  | same =>
    apply JsProof.arithmetic_iff.mpr
    simp only [binary, value, JsProof.calculate, JsProof.Value.eqv, decide_true]
  | different ne =>
    apply JsProof.arithmetic_iff.mpr
    simp only [binary, value, JsProof.calculate, JsProof.Value.eqv, decide_eq_false ne]

/-- An M1 argument frame saves the caller environment. A unary call
    cannot observe that saved copy because no argument remains to read. -/
inductive Frames (t : Target) : Stack → JsProof.Stack → Prop where
  | empty : Frames t [] []
  | left : Frames t k l → Frames t (.left op b n :: k)
      (.left (binary op) (t.lower b) (t.env n) :: l)
  | right : Frames t k l → Frames t (.right op v :: k)
      (.right (binary op) (value v) :: l)
  | branch : Frames t k l → Frames t (.branch a b n :: k)
      (.branch (t.lower a) (t.lower b) (t.env n) :: l)
  | call : Frames t k l → Frames t (.call :: k) (.arg t.function [] [] saved :: l)

inductive Rel (t : Target) : State → JsProof.State → Prop where
  | eval : Frames t k l → Rel t (.eval n e k) (.eval (t.env n) (t.lower e) l trace)
  | resume : Frames t k l → Rel t (.resume v k) (.resume (.ret (value v)) l trace)

inductive Counted (p : JsProof.Program) : Nat → JsProof.State → JsProof.State → Prop where
  | refl : Counted p 0 x x
  | next : JsProof.Step p x y → Counted p n y z → Counted p (n+1) x z

variable {t : Target} {x y : State} {s u : JsProof.State} {n fuel : Nat}

theorem step (h : Step t.scheme.body x y) (matchState : Rel t x s) :
    ∃ u, JsProof.Step t.program s u ∧ Rel t y u := by
  cases h with
  | argument =>
    cases matchState with
    | eval frames => exact ⟨_, .var (t.argument _), .resume frames⟩
  | literal =>
    cases matchState with
    | eval frames => exact ⟨_, .lit, .resume frames⟩
  | binary =>
    cases matchState with
    | eval frames => exact ⟨_, .bin, .eval (.left frames)⟩
  | condition =>
    cases matchState with
    | eval frames => exact ⟨_, .cond, .eval (.branch frames)⟩
  | recursive =>
    cases matchState with
    | eval frames => exact ⟨_, .firstArg t.lookup, .eval (.call frames)⟩
  | right =>
    cases matchState with
    | resume frames =>
      cases frames with
      | left rest => exact ⟨_, .strict (strict _), .eval (.right rest)⟩
  | apply arithmeticStep =>
    cases matchState with
    | resume frames =>
      cases frames with
      | right rest => exact ⟨_, .apply (arithmetic arithmeticStep), .resume rest⟩
  | yes =>
    cases matchState with
    | resume frames =>
      cases frames with
      | branch rest => exact ⟨_, .yes rfl, .eval rest⟩
  | no =>
    cases matchState with
    | resume frames =>
      cases frames with
      | branch rest => exact ⟨_, .no rfl, .eval rest⟩
  | enter =>
    cases matchState with
    | resume frames =>
      cases frames with
      | call rest => exact ⟨_, .enterBody, .eval rest⟩

theorem path (h : Steps t.scheme.body n x y) (matchState : Rel t x s) :
    ∃ u, Counted t.program n s u ∧ Rel t y u := by
  induction h generalizing s with
  | refl => exact ⟨_, .refl, matchState⟩
  | next first _ ih =>
    obtain ⟨_, first', related⟩ := step first matchState
    obtain ⟨_, rest, final⟩ := ih related
    exact ⟨_, .next first' rest, final⟩

variable {p : JsProof.Program}

theorem Counted.path (h : Counted p n s u) : JsProof.Path p s u := by
  induction h with
  | refl => exact .refl
  | next first _ ih => exact .more first ih

theorem Counted.shift (h : Counted p n s u) (fuel : Nat) :
    JsProof.run p (n + fuel) s = JsProof.run p fuel u := by
  induction h with
  | refl => rw [Nat.zero_add]
  | next first _ ih =>
    rw [Nat.succ_add, JsProof.run, JsProof.tick_spec.mp first]
    exact ih

theorem Counted.short (h : Counted p n s u) (lt : fuel < n) :
    JsProof.run p fuel s = .exhausted := by
  induction h generalizing fuel with
  | refl => exact False.elim (Nat.not_lt_zero _ lt)
  | next first _ ih =>
    cases fuel with
    | zero => cases first <;> rfl
    | succ fuel =>
      rw [JsProof.run, JsProof.tick_spec.mp first]
      exact ih (Nat.lt_of_succ_lt_succ lt)

theorem Counted.budget {out trace} (h : Counted p n s (.resume out [] trace)) (fuel : Nat) :
    JsProof.run p fuel s = if n ≤ fuel then .done out trace else .exhausted := by
  split
  · rename_i le
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq, h.shift]
    cases extra <;> rfl
  · exact h.short (Nat.lt_of_not_ge (by assumption))

theorem initial (t : Target) (x : Int) :
    Rel t (start t.scheme.body x) (t.initial x) :=
  .eval .empty

/-- A successful execution maps to the same result on the old machine
    with exactly the same least fuel and its concrete recorded history. -/
theorem execution {input actual : Int} (t : Target)
    (h : Exec t.scheme.body input actual n) :
    ∃ trace, JsProof.Exec t.program (t.initial input) (.ret (.big actual)) trace ∧
      ∀ fuel, JsProof.run t.program fuel (t.initial input) =
        if n ≤ fuel then .done (.ret (.big actual)) trace else .exhausted := by
  obtain ⟨_, steps, final⟩ := path h (initial t input)
  cases final with
  | resume frames =>
    cases frames with
    | empty => exact ⟨_, steps.path, steps.budget⟩

theorem exhausted {input : Int} (t : Target)
    (h : Diverges t.scheme.body (start t.scheme.body input)) (fuel : Nat) :
    JsProof.run t.program fuel (t.initial input) = .exhausted := by
  obtain ⟨_, longer⟩ := h (fuel+1)
  obtain ⟨_, steps, _⟩ := path longer (initial t input)
  exact steps.short (Nat.lt_succ_self _)

theorem no_completion {input : Int} (t : Target)
    (h : Diverges t.scheme.body (start t.scheme.body input)) (out trace) :
    ¬ JsProof.Exec t.program (t.initial input) out trace := by
  intro finished
  obtain ⟨fuel, enough⟩ := JsProof.complete finished
  have bad := exhausted t h fuel
  rw [enough fuel (Nat.le_refl _)] at bad
  cases bad

/-- Equality of the result domains in both directions. In particular,
    the lowered function cannot have an alternative abrupt completion. -/
theorem completion_iff (t : Target) (input : Int) (out : JsProof.Completion) :
    (∃ trace, JsProof.Exec t.program (t.initial input) out trace) ↔
    t.scheme.Reaches input ∧ out = .ret (.big (t.scheme.fold (t.scheme.depth input))) := by
  constructor
  · rintro ⟨trace, old⟩
    by_cases hit : input = t.scheme.input (t.scheme.depth input)
    · have r := (t.scheme.reaches_iff input).mpr hit
      obtain ⟨_, computed, _⟩ := execution t (Scheme.reaches_exec r)
      exact ⟨r, (JsProof.deterministic old computed).1⟩
    · have infinite := Scheme.diverges (fun h => hit ((t.scheme.reaches_iff input).mp h))
      exact False.elim (no_completion t infinite out trace old)
  · rintro ⟨r, rfl⟩
    obtain ⟨trace, computed, _⟩ := execution t (Scheme.reaches_exec r)
    exact ⟨trace, computed⟩

theorem source_budget {text input actual steps}
    (parsed : Source.Corresponds text t.source)
    (run : Source.Executes text input actual steps) :
    ∃ trace, JsProof.Exec t.program (t.initial input) (.ret (.big actual)) trace ∧
      ∀ fuel, JsProof.run t.program fuel (t.initial input) =
        if steps ≤ fuel then .done (.ret (.big actual)) trace else .exhausted := by
  apply execution t
  exact (t.scheme.exec_iff _ _ _).mpr ((parsed.executes_iff _ _ _).mp run)

theorem source_completion_iff {text} (parsed : Source.Corresponds text t.source)
    (input : Int) (out : JsProof.Completion) :
    (∃ trace, JsProof.Exec t.program (t.initial input) out trace) ↔
      ∃ actual steps, out = .ret (.big actual) ∧ Source.Executes text input actual steps := by
  constructor
  · intro finished
    obtain ⟨hit, eq⟩ := (completion_iff t input out).mp finished
    exact ⟨_, _, eq, t.source, parsed, Scheme.reaches_exec hit⟩
  · rintro ⟨_, _, rfl, observed⟩
    obtain ⟨_, computed, _⟩ := source_budget parsed observed
    exact ⟨_, computed⟩

theorem source_divergent_iff {text} (parsed : Source.Corresponds text t.source) (input : Int) :
    Source.Divergent text input ↔
      ∀ fuel, JsProof.run t.program fuel (t.initial input) = .exhausted := by
  rw [parsed.divergent_iff]
  constructor
  · exact fun misses => exhausted t (Scheme.diverges misses)
  · intro empty hit
    obtain ⟨_, _, budget⟩ := execution t (Scheme.reaches_exec hit)
    have bad := empty (cost (t.scheme.depth input))
    rw [budget, ite_eq_left (Nat.le_refl _)] at bad
    cases bad

end JsProof.Descent.M1
