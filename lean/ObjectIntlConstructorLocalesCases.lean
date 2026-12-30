import ObjectIntlConstructorLocalesMatch
import ObjectArrayDenseTrace

/-!
The invalid-tag branch stops before the options continuation for every
matcher, whereas normal rows check the exact option read and resolved slot.
The duration script uses Array.prototype.forEach for the matcher pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ConstructorLocales
open Values (Text)
open Options (ascii)
open Locales (text)
open Canonical (Tags)
open ArrayCallback.Dense (buffer)
open Filter (Choice noArguments listAPI)
set_option exponentiation.threshold 4096

structure Row where
  input : Input
  expected : Option Tags
  deriving DecidableEq, Lean.ToExpr, Repr

def states : Option Tags → Option Text → Bool
  | none, none => true
  | some names, some name => Canonical.admitted name names
  | _,_ => false

def Row.valid (f : Family) (r : Row) :=
  r.input.request.any fun names => observed f names && states r.expected (first f names)

def expectedNames (home : Text) : Option Tags → Tags
  | none => [home]
  | some names => names

theorem contains {xs selected} (ok : states xs selected = true) (home : Text) :
    selected.getD home ∈ expectedNames home xs := by
  cases xs with
  | none =>
    cases selected with
    | none => exact .head _
    | some _ => cases ok
  | some names =>
    cases selected with
    | none => cases ok
    | some name => exact Canonical.admits ok

def Row.Holds (f : Family) (d : Data) (r : Row) :=
  ∃ names, Requested r.input names ∧
    ∀ c ∈ f.choices, Matcher c noArguments ∧
      Resolved f (answer d c names) ∧ answer d c names ∈ expectedNames d.home r.expected

theorem normal {f : Family} {d : Data} {r : Row} (data : Matches f d)
    (ok : r.valid f = true) : r.Holds f d := by
  rw [Row.valid] at ok
  cases eq : r.input.request with
  | none => rw [eq] at ok; cases ok
  | some names =>
    rw [eq] at ok
    change (observed f names && states r.expected (first f names)) = true at ok
    obtain ⟨scope,check⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨names,requested eq,?_⟩
    intro c _
    refine ⟨uses c noArguments,exposed _ _,?_⟩
    rw [answer,data c names scope]
    exact contains check _

inductive Bad where
  | oed | privateUse
  deriving DecidableEq, Lean.ToExpr, Repr

def Bad.tag : Bad → Text
  | .oed => ascii "en-GB-oed"
  | .privateUse => ascii "x-private"

def Bad.choices (f : Family) : Bad → List Choice
  | .oed => f.choices
  | .privateUse => [.lookup]

def Bad.heap (x : Bad) := (noArguments.allocate (buffer (some 5) [text x.tag])).2
def Bad.result (x : Bad) (c : Choice) :=
  Canonical.collectInput listAPI (c.caller x.heap) (.object noArguments.nodes.length)

theorem early (x : Bad) (c : Choice) :
    x.result c = some (Canonical.range listAPI (c.caller x.heap)) := by
  cases x <;> cases c <;> rfl

def Bad.Rejected (f : Family) (x : Bad) :=
  Locales.Fails (.singleton x.tag) .range ∧
    ∀ c ∈ x.choices f, ∀ (A : Type) (options : Tags → Filter.Memory →
      Option (Outcome Filter.State A)),
      Outcome.after (x.result c) options =
        some (.throwValue (.object (c.caller x.heap).nodes.length),
          ((c.caller x.heap).allocate {prototype:=some listAPI.rangeProto}).2)

theorem abrupt (f : Family) (x : Bad) : x.Rejected f := by
  refine ⟨Locales.Input.checked (by cases x <;> rfl),?_⟩
  intro c _ A k
  rw [early]
  rfl

def callbacks (f : Family) := f.choices.map (fun c => text c.name)
def Iterate (f : Family) :=
  ∀ (S : Type) (h : Heap S) call fn p (success : Value → Bool),
    let args := callbacks f
    let (i,t) := h.allocate (buffer p args)
    args.all success = true →
      ArrayCallback.Executes (ArrayCallback.Dense.ops call fn success) t
        (ArrayCallback.Dense.request i fn)
        ⟨.normal .undef,t,ArrayCallback.Dense.events i fn 0 args⟩

theorem iterate (f : Family) : Iterate f := by
  intro S h call fn p success
  dsimp only
  intro ok
  have bound : (callbacks f).length ≤ Arrays.maxLength := by cases f <;> decide
  exact ArrayCallback.Dense.executes call fn (h.node_allocate (buffer p (callbacks f))) bound ok

end JsProof.Objects.Intl.ConstructorLocales
