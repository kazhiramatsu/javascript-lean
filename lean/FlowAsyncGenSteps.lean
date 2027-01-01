import FlowJobQueue
import Test262AsyncGen

/-! A handler can read the live world, block, change the world, or
    compose effects. A blocked effect gives no final trace. A rejected
    promise is an ordinary state change which can enqueue more work. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

abbrev Job := Async.Job Tag
abbrev Code := Flow.Plan World Unit (List Job)
abbrev Action := Code Unit
abbrev System := Flow.System World Unit (List Job)

def Exact (code : Action) (s : World) (result : Option World) : Prop :=
  ∀ {sys : System} {t : World}, Runs sys code s () t ↔ result = some t

def step (op : World → Option World) : Action :=
  .action (fun s => (op s).map (fun t => ((),t))) "missing generator effect"

def follow (code rest : Action) : Action :=
  code.bind fun _ => rest

def require (cond : Prop) [Decidable cond] (code : Action) : Action :=
  if cond then code else .blocked "invalid generator phase or result"

def choose {A : Type} (o : Option A) (k : A → Action) : Action :=
  match o with
  | none => .blocked "missing generator input"
  | some x => k x

variable {s u : World} {code rest : Action} {result : Option World}

theorem Exact.blocked {msg : String} : Exact (.blocked msg) s none := by
  intro sys t
  constructor <;> intro bad <;> cases bad

theorem Exact.read {k : World → Action} (ok : Exact (k s) s result) :
    Exact (.read k) s result := by
  intro sys t
  exact Runs.read_iff.trans ok

theorem Exact.write (ok : Exact code u result) : Exact (.write u code) s result := by
  intro sys t
  exact Runs.write_iff.trans ok

theorem Exact.stop {next : World} :
    Exact (.write next (.done ())) s (some next) := by
  intro sys t
  rw [Runs.write_iff,Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Exact.step (op : World → Option World) :
    Exact (step op) s (op s) := by
  intro sys t
  rw [AsyncGenComposition.step,Runs.action_iff]
  cases op s with
  | none => constructor <;> intro bad <;> cases bad
  | some =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl,Option.some.injEq]

theorem Exact.follow {op : World → Option World} (first : Exact code s result)
    (tail : ∀ a, Exact rest a (op a)) :
    Exact (follow code rest) s (result >>= op) := by
  intro sys t
  rw [AsyncGenComposition.follow,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,a,one,two⟩
    rw [first.mp one]
    exact (tail a).mp two
  · cases h : result with
    | none => intro bad; cases bad
    | some a => exact fun run => ⟨(),a,first.mpr h,(tail a).mpr run⟩

theorem Exact.require (cond : Prop) [Decidable cond] (ok : Exact code s result) :
    Exact (require cond code) s (do guard cond; result) := by
  by_cases tested : cond
  · rw [AsyncGenComposition.require,guard,ite_eq_left tested,ite_eq_left tested]
    exact ok
  · rw [AsyncGenComposition.require,guard,ite_eq_right tested,ite_eq_right tested]
    exact blocked

theorem Exact.choose {A : Type} (o : Option A) {k : A → Action} {op : A → Option World}
    (ok : ∀ x, Exact (k x) s (op x)) :
    Exact (choose o k) s (o >>= op) := by
  cases o with
  | none => exact blocked
  | some x => exact ok x

end JsProof.Test262.AsyncGenComposition
