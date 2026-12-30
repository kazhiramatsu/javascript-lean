import Test262DerivedThisInvoke
import NumberPrecision

/-!
A parent can replace its provisional receiver. The returned object carries an own data property set by the body, and retains Object.prototype as its prototype, irrespective of newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedReturn
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Number)
open GeneratorMeta (flag hidden fn)
open TargetSuper (build args Ran value)
open FunctionNew (noop)

def property := key "prp"
def absent := key "prp1"
def ownKey := key "hasOwnProperty"
def callKey := key "call"

def integer (n : Int) := Objects.Value.primitive (.number (.ofInt n))

structure Pair where
  a : Int
  b : Int
  deriving Lean.ToExpr, DecidableEq, Repr

def Pair.args (p : Pair) := [integer p.a,integer p.b]
def Pair.sum (p : Pair) := integer (p.a+p.b)
def Pair.Exact (p : Pair) :=
  ∀ x ∈ [p.a,p.b,p.a+p.b], (Number.ofInt x).finiteUnits =
    some (decide (x < 0),x.natAbs*2^1074)

/-- The signed inputs and sum are exactly representable in binary64. -/
theorem exact_pair {p : Pair} (ha : p.a.natAbs ≤ 2^53) (hb : p.b.natAbs ≤ 2^53)
    (hc : (p.a+p.b).natAbs ≤ 2^53) : p.Exact := by
  intro x member
  cases member with
  | head => exact Number.int_exact ha
  | tail _ m =>
    cases m with
    | head => exact Number.int_exact hb
    | tail _ m =>
      cases m with
      | head => exact Number.int_exact hc
      | tail _ m => cases m

def ordinary (h : Store) :=
  FunctionNew.Base.construct deny noop 0 2 h.nodes.length h

def replace (p : Pair) : FunctionNew.Base.Body Unit := fun _ h => do
  let (.normal (.object i),t) ← ordinary h | none
  let (.normal true,u) ← Objects.set deny t i property p.sum (.object i) t.nodes.length | none
  pure (.normal (.object i),u)

def invoke (p : Pair) : Build := fun h f xs target => do
  guard (xs = p.args)
  build (fun _ _ _ => replace p) h f xs target

def born := FunctionNew.Base.fresh 0 (.object 0)
def make (p : Pair) := born.put property (.fresh p.sum)

def provisional (h : Store) (proto : ObjectId) :=
  (h.allocate (FunctionNew.Base.fresh 0 (.object proto))).2

def after (p : Pair) (h : Store) (proto : ObjectId) :=
  ((provisional h proto).allocate (make p)).2

structure Replaced (p : Pair) (h : Store) (target proto : ObjectId) (t : Store) : Prop where
  exact : p.Exact
  targetPrototype : Get deny h target (key "prototype") (.object target) h.nodes.length
    (.normal (.object proto),h)
  selected : FunctionNew.Base.Constructed deny (replace p) 0 target h.nodes.length h
    (.normal (.object (h.nodes.length+1)),t)
  oldAbsent : h.node h.nodes.length = none
  newAbsent : h.node (h.nodes.length+1) = none
  retained : t.node h.nodes.length = some (FunctionNew.Base.fresh 0 (.object proto))
  replacement : t.node (h.nodes.length+1) = some (make p)
  data : Get deny t (h.nodes.length+1) property (.object (h.nodes.length+1)) 1 (.normal p.sum,t)

/-- Every successful body allocates an ordinary Object, writes the exact sum,
and returns that second identity. No setter or prototype replacement is implicit. -/
theorem replaced_iff {p : Pair} {self i : Nat} {h t : Store} :
    replace p self h = some (.normal (.object i),t) ↔
    ∃ u, FunctionNew.Base.Constructed deny noop 0 2 h.nodes.length h (.normal (.object i),u) ∧
      Objects.Set deny u i property p.sum (.object i) u.nodes.length (.normal true,t) := by
  constructor
  · intro ok
    unfold replace at ok
    obtain ⟨⟨c,u⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal x =>
      cases x with
      | object j =>
        obtain ⟨⟨r,v⟩,w,ok⟩ := Assign.bind_some_iff.mp ok
        cases r with
        | normal b =>
          cases b with
          | false => cases ok
          | true => cases ok; exact ⟨u,FunctionNew.Base.construct_iff.mp first,set_iff.mpr w⟩
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨u,created,write⟩
    unfold replace
    exact Assign.bind_some_iff.mpr ⟨_,FunctionNew.Base.construct_iff.mpr created,
      Assign.bind_some_iff.mpr ⟨_,set_iff.mp write,rfl⟩⟩

def p12 : Pair := ⟨1,2⟩
def p2m : Pair := ⟨2,-1⟩
def p34 : Pair := ⟨3,4⟩

theorem precise : p12.Exact ∧ p2m.Exact ∧ p34.Exact :=
  ⟨exact_pair (by decide) (by decide) (by decide),
   exact_pair (by decide) (by decide) (by decide),
   exact_pair (by decide) (by decide) (by decide)⟩

end JsProof.Test262.DerivedReturn
