import Test262ReferenceUpdateGetter

/-!
For an absent base property the result of the update itself is observed, followed by HasProperty. For an existing data property the test observes a separate Get after the write. Scalar bindings and global object keys can differ in configurability.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceUpdate
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open Objects.Update (Position Operation)
open Compound.ArithmeticNumber (sum)

inductive Kind where
  | scalar (globalThis : Bool)
  | map (present : Bool) (pos : Position)
  | getter
  deriving Lean.ToExpr, DecidableEq

def expected : Kind → List V
  | .scalar _ => []
  | .map _ _ => [nan]
  | .getter => [str "number",str "number",num 1]

structure Trace where
  final : World
  checks : List V

def scalar (strict globalThis : Bool) : Option Trace := do
  let h := start (if globalThis then [] else ["x"])
  let (v,t) ← if globalThis then do
      let (.normal v,t) ← Objects.get (context "" strict).calls h 0 (key "x") (.object 0)
        h.nodes.length | none
      pure (v,t)
    else read "x" strict h
  let (absent,t) ← read "undefined" strict t
  guard (GeneratorMeta.strict v absent)
  let (.normal _,u) ← if globalThis then Objects.Update.run (member strict true) (op .after) t
    else Objects.Update.run (lexical strict "x") (op .after) t | none
  let (actual,u) ← read "x" strict u
  let (absent,u) ← read "undefined" strict u
  guard (!GeneratorMeta.strict actual absent)
  pure ⟨u,[]⟩

def withNaN := global.put (key "NaN") (.data nan false false false)
def object (present : Bool) := if present then ordinary.put (key "foo") (.fresh (str "bar"))
  else ordinary

def initialized (present : Bool) : World :=
  ((state (withNaN.put (key "__map") (cell (.object 4)))).allocate (object present)).2

def captured (present : Bool) (strict : Bool) : Option World :=
  put "__map" (fun h _ =>
      let (i,t) := h.allocate (object present)
      some (.normal (.object i),t))
    (state (VariableHoist.reserve false withNaN (key "__map"))) strict

def load (strict : Bool) (h : World) : Option (V × World) := do
  let (.object i,t) ← read "__map" strict h | none
  let (.normal v,t) ← Objects.get (context "" strict).calls t i (key "foo") (.object i)
    t.nodes.length | none
  pure (v,t)

def filled (strict present : Bool) (pos : Position) : Option Trace := do
  let h ← captured present strict
  let (.normal result,t) ← Objects.Update.run (member strict false) (op pos) h | none
  let (actual,t) ← if present then load strict t else some (result,t)
  let (expected,t) ← read "NaN" strict t
  guard (Properties.same actual expected)
  if present then pure ⟨t,[actual]⟩
  else
    let (.object i,u) ← read "__map" strict t | none
    let some _ ← Objects.search u i (key "foo") u.nodes.length | none
    pure ⟨u,[actual]⟩

def typeof (strict : Bool) : Option Trace := do
  let h ← Getter.apply strict
  let (x,h) ← Getter.observe strict "x" h
  let (y,h) ← Getter.observe strict "y" h
  let (count,h) ← read "count" strict h
  pure ⟨h,[.primitive (.text x),.primitive (.text y),count]⟩

def run (strict : Bool) : Kind → Option Trace
  | .scalar globalThis => scalar strict globalThis
  | .map present pos => filled strict present pos
  | .getter => typeof strict

def afterMap :=
  ((state (withNaN.put (key "__map") (cell (.object 4)))).allocate
    (ordinary.put (key "foo") (.fresh nan))).2

def final : Kind → World
  | .scalar globalThis => state (global.put (key "x") (cell nan globalThis))
  | .map _ _ => afterMap
  | .getter => Getter.stored 1

theorem lookup (strict present : Bool) (pos : Position) :
    captured present strict = some (initialized present) ∧
    Objects.Update.Executes (member strict false) (op pos) (initialized present)
      (.normal nan,afterMap) ∧
    load strict afterMap = some (nan,afterMap) := by
  cases strict <;> cases present <;> cases pos <;>
    exact ⟨rfl,Objects.Update.run_iff.mp rfl,rfl⟩

theorem scalar_effect (strict : Bool) :
    Objects.Update.Executes (lexical strict "x") (op .after) (start ["x"])
      (.normal nan,final (.scalar false)) ∧
    Objects.Update.Executes (member strict true) (op .after) (start [])
      (.normal nan,final (.scalar true)) := by
  cases strict <;> exact ⟨Objects.Update.run_iff.mp rfl,Objects.Update.run_iff.mp rfl⟩

theorem evaluated (strict : Bool) (k : Kind) :
    run strict k = some ⟨final k,expected k⟩ := by
  cases k with
  | getter => cases strict <;> rfl
  | scalar x => cases strict <;> cases x <;> rfl
  | map present pos => cases strict <;> cases present <;> cases pos <;> rfl

end JsProof.Test262.ReferenceUpdate
