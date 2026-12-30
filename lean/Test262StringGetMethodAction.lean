import Test262StringGetMethodFallback

/-! Model the two assertion forms separately. A normal assertion needs
a nullish hook and a successful ToString of the actual pattern object.
A throw assertion uses a missing second argument and never needs
toString. The pattern and method identities survive either assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

inductive Helper where
  | same | compareArray | deepEqual
  deriving Lean.ToExpr, DecidableEq

def helper : Expected → Helper
  | .parts .. => .compareArray
  | .deep .. => .deepEqual
  | _ => .same

structure Program where
  query : Text
  normal : List Element
  subject : Text
  expected : Expected
  errors : List Element
  probe : Text
  expectTypeError : Bool
  deriving Lean.ToExpr

def Program.maker (p : Program) : Maker := ⟨p.expected.method,p.query⟩

def condition (p : Program) (h : World) (v : Objects.Value) (fail : Bool) :=
  if fail then !nullish v && p.expectTypeError
  else nullish v && converts p.maker (created p.maker h v) (fresh h)

def action (p : Program) (fail : Bool) : Indexed.Action Unit := fun h v => do
  guard (bound p.maker h v && condition p h v fail)
  return created p.maker h v

def Observed (p : Program) (h : World) (v : Objects.Value) (t : World) (fail : Bool) :=
  let i := fresh h
  let o := ops p.maker i
  if fail then
    nullish v = false ∧ p.expectTypeError = true ∧
      ∀ ed, Protocol.Executed ed o (Request p.maker i p.probe .undef) t (.typeError,t)
  else
    nullish v = true ∧
      (∀ ed, Protocol.Executed ed o (Request p.maker i p.subject p.expected.arg) t (.normal none,t)) ∧
      toText o.strings t (text p.subject) = some (.normal p.subject,t) ∧
      Coerced o.strings t (.object i) .string o.strings.codec.asText (.normal p.query,t) ∧
      Compared p.subject p.query p.expected

structure Assertion (p : Program) (fail : Bool) (h : World) (v : Objects.Value) (t : World) : Prop where
  freshMethod : t = created p.maker h v
  linked : Bound p.maker h v
  get : ∀ call, Get call t (fresh h) p.maker.key (.object (fresh h)) t.nodes.length (.normal v,t)
  outcome : Observed p h v t fail

theorem assertion {p : Program} (small : allowed p.subject = true)
    (good : Compared p.subject p.query p.expected)
    (ok : action p fail h v = some t) :
    Assertion p fail h v t := by
  obtain ⟨_,held,rest⟩ := Assign.bind_some_iff.mp ok
  cases rest
  obtain ⟨init,obs⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded held)
  have b := bound_ok init
  refine ⟨rfl,b,(lookup b.read).2,?_⟩
  cases fail with
  | false =>
    obtain ⟨yes,render⟩ := Bool.and_eq_true_iff.mp obs
    exact ⟨yes,missing b yes _ _,subject _ _ small,converted render,good⟩
  | true =>
    obtain ⟨no,err⟩ := Bool.and_eq_true_iff.mp obs
    have absent := (Bool.not_eq_true' _).mp no
    exact ⟨absent,err,invalid b absent _ _⟩

end JsProof.Test262.StringGetMethod
