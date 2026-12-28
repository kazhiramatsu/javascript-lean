import Test262RegExpParse
import Test262RegExpMatchInput
import Test262RegExpUnitNext

/-! Resolve the intrinsic method through the actual receiver, evaluate
the argument, then dispatch. The internal matcher identity is tied to
a fresh literal. It cannot be inherited by a non-RegExp object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCursor
open Objects
open StringScripts (World State)
open RegExpSyntax (Literal)
open RegExpMatch (Lookup)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open PrimitiveHome (key)
open Outcome (after Follows)

inductive Method where
  | exec | test
  deriving Repr, Lean.ToExpr, DecidableEq

def method : String → Option Method
  | "exec" => some .exec
  | "test" => some .test
  | _ => none

def testId := RegExpMatch.initial.heap.nodes.length

def Method.target : Method → Key × ObjectId
  | .exec => (RegExpExec.execKey,builtinExec)
  | .test => (key "test",testId)

def Method.lookup (m : Method) (i : ObjectId) : Lookup :=
  ⟨i,m.target.1,.object m.target.2⟩

def initial : World :=
  let h := RegExpMatch.initial.heap
  let base := (h.node StringFlags.prototype).getD {}
  let t := (h.allocate (StringScripts.proto RegExpIterator.functionPrototype)).2
  t.setNode StringFlags.prototype (base.put (key "test") (BoxedBrand.link testId))

structure Context where
  id : ObjectId
  code : RegExpCore.Code

def create (s : Literal) (h : World) : Context × World :=
  let (i,t) := StringFlags.create ⟨h,{}⟩ s.flags
  (⟨i,s.code⟩,t.heap)

theorem allocated (s : Literal) (h : World) :
    let (c,t) := create s h
    h.node c.id = none ∧ t.node c.id = some StringFlags.literal ∧ c.code = s.code :=
  ⟨h.allocate_fresh StringFlags.literal,h.node_allocate StringFlags.literal,rfl⟩

theorem lookup (s : Literal) (m : Method) :
    let (c,h) := create s initial
    (m.lookup c.id).Read h := by
  cases m <;> exact get_iff.mpr rfl

def Context.slots (c : Context) : RegExpCore.Slots :=
  fun i => if i = c.id then some c.code else none

theorem Context.branded (c : Context) : c.slots c.id = some c.code := by
  rw [slots,ite_eq_left rfl]

def Context.library (c : Context) := RegExpCore.dispatch ops c.slots builtinExec

def boolean (b : Bool) := Objects.Value.primitive (.flag b)

def call (c : Context) (m : Method) (h : World) (arg : Objects.Value) :
    Option (Outcome State Objects.Value) :=
  match m with
  | .exec => RegExpUnit.expose (RegExpCore.exec ops c.slots h (.object c.id) arg)
  | .test => after (RegExpUnit.test c.library h (.object c.id) arg)
      fun b t => some (.normal (boolean b),t)

def Called (c : Context) (m : Method) (h : World) (arg : Objects.Value) :=
  match m with
  | .exec =>
    Follows (Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText)
      fun text t => RegExpCore.Executed ops c.code t c.id text)
        fun a t out => (Objects.Completion.normal (RegExpUnit.external a),t) = out
  | .test =>
    Follows (Follows (Strings.Coerced c.library.strings h arg .string
      c.library.strings.codec.asText) fun text t =>
        Follows (RegExpExec.Executes c.library t c.id text)
          fun a u out => (Objects.Completion.normal a.isSome,u) = out)
      fun b t out => (Objects.Completion.normal (boolean b),t) = out

theorem call_iff {c : Context} :
    call c m h arg = some out ↔ Called c m h arg out := by
  cases m with
  | exec =>
    exact Outcome.after_iff (fun _ => RegExpCore.exec_iff c.branded) fun _ _ =>
      ⟨Option.some.inj,congrArg some⟩
  | test =>
    exact Outcome.after_iff (fun _ => RegExpUnit.test_iff) fun _ _ =>
      ⟨Option.some.inj,congrArg some⟩

abbrev Evaluate := World → Option (Objects.Value × World)

def invoke (c : Context) (m : Method) (h : World) (eval : Evaluate) :
    Option (Outcome State Objects.Value) := do
  if (m.lookup c.id).check h then
    let (v,t) ← eval h
    call c m t v
  else none

def Invoked (c : Context) (m : Method) (h : World) (eval : Evaluate)
    (out : Outcome State Objects.Value) :=
  (m.lookup c.id).Read h ∧ ∃ v t, eval h = some (v,t) ∧ Called c m t v out

theorem invoked (ok : invoke c m h eval = some out) : Invoked c m h eval out := by
  unfold invoke at ok
  split at ok
  next yes =>
    obtain ⟨⟨v,t⟩,arg,result⟩ := Assign.bind_some_iff.mp ok
    exact ⟨Lookup.read yes,v,t,arg,call_iff.mp result⟩
  next => cases ok

def argument (s : Values.Text) : Evaluate := fun h => some (.primitive (.text s),h)

end JsProof.Test262.RegExpCursor
