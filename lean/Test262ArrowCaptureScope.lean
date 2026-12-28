import Test262ArrowShape
import Test262CallArgumentsBinding
import ObjectCallbackFrames

/-!
ECMA-262 (2025), GetThisEnvironment, GetNewTarget and §§10.2–3, 15.3,
20.2.3.1–3. These ordinary activations have initialized immutable this and
new.target. A lexical frame contributes parameters to name lookup and no
this binding. The apply requests have no array argument. The bound closure
records the supplied this and bound arguments before invoking its target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

structure Home where
  receiver : V
  newTarget : Option ObjectId

def Home.target (h : Home) : V :=
  match h.newTarget with
  | none => .undef
  | some i => .object i

inductive Context where
  | function (home : Home) (locals : Env)
  | lexical (outer : Context) (locals : Env)

def Context.thisEnvironment : Context → Home
  | .function home _ => home
  | .lexical outer _ => outer.thisEnvironment

def Context.lookup (x : String) : Context → Option V
  | .function _ env => fetch x env
  | .lexical outer env => fetch x env <|> outer.lookup x

def Context.push (outer : Context) (xs : List Env) : Context :=
  xs.foldl Context.lexical outer

theorem skip_lexical (outer : Context) (xs : List Env) :
    (outer.push xs).thisEnvironment = outer.thisEnvironment := by
  induction xs generalizing outer with
  | nil => rfl
  | cons env tail ih => exact ih (.lexical outer env)

theorem lookup_agrees (home outer locals x) :
    (Context.lexical (.function home outer) locals).lookup x =
      (ArrowBindings.Scope.mk locals outer).lookup x := rfl

inductive Body where
  | receiver
  | target
  | conditional (yes no : Nat)
  | arguments
  deriving Repr, Lean.ToExpr

structure Closure where
  context : Context
  formal : String
  body : Body

def Body.eval (c : Context) : Body → Option V
  | .receiver => some c.thisEnvironment.receiver
  | .target => some c.thisEnvironment.target
  | .conditional yes no =>
    some (num (if Objects.ArrayCallback.truth c.thisEnvironment.target then yes else no))
  | .arguments => c.lookup "arguments"

def Closure.activate (c : Closure) (args : List V) : Context :=
  .lexical c.context (initializeNames [c.formal] args)

def Closure.invoke (c : Closure) (_this : V) (args : List V) : Option V :=
  c.body.eval (c.activate args)

theorem lexical (c : Closure) (receiver other args) :
    c.invoke receiver args = c.invoke other args := rfl

theorem receiver (ctx name r args) :
    (Closure.mk ctx name .receiver).invoke r args = some ctx.thisEnvironment.receiver := rfl

theorem new_target (ctx name r args) :
    (Closure.mk ctx name .target).invoke r args = some ctx.thisEnvironment.target := rfl

theorem branch (home : Home) (env name yes no r args) :
    (Closure.mk (.function home env) name (.conditional yes no)).invoke r args =
      some (num (if home.newTarget.isSome then yes else no)) := by
  obtain ⟨receiver,target⟩ := home
  cases target <;> rfl

theorem inherit_arguments (ctx : Context) (r args) :
    (Closure.mk ctx "_" .arguments).invoke r args = ctx.lookup "arguments" := by
  cases args <;> rfl

theorem bind_arguments (ctx : Context) (r x args) :
    (Closure.mk ctx "arguments" .arguments).invoke r (x::args) = some x := rfl

theorem omit_arguments (ctx : Context) (r) :
    (Closure.mk ctx "arguments" .arguments).invoke r [] = some .undef := rfl

/-- Binding prepends arguments and replaces the supplied this argument.
Lexical-this selection still occurs in the target's activation. -/
structure Bound where
  target : Closure
  receiver : V
  args : List V

def Bound.invoke (bound : Bound) (_this : V) (args : List V) :=
  bound.target.invoke bound.receiver (bound.args ++ args)

theorem bound_receiver (ctx name r args extra self) :
    (Bound.mk ⟨ctx,name,.receiver⟩ r args).invoke self extra =
      some ctx.thisEnvironment.receiver := rfl

theorem bound_argument (ctx r first rest self more) :
    (Bound.mk ⟨ctx,"arguments",.arguments⟩ r (first::rest)).invoke self more =
      some first := rfl

inductive Dispatch where
  | method | apply | call | bind
  deriving Repr, Lean.ToExpr

def Dispatch.invoke (c : Closure) (holder other : V) : Dispatch → Option V
  | .method => c.invoke holder []
  | .apply => c.invoke other []
  | .call => c.invoke other []
  | .bind => (Bound.mk c other []).invoke .undef []

theorem dispatch (c : Closure) (holder other : V) (way : Dispatch) :
    way.invoke c holder other = c.invoke .undef [] := by cases way <;> rfl

end JsProof.Test262.ArrowCapture
