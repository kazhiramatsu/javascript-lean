import Test262RestArgumentsPack
import Test262CallTargetFrame

/-!
The argument-forwarding methods share the ordinary argument provider. A session ends at parameter initialization. The body reads the binding in the resulting heap. All discarded sessions are independent because no allocation escapes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestArguments
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)

def deny : Calls ArrayScripts.State := fun _ _ _ h => (.typeError,h)
def ops : ArraySearch.Ops ArrayScripts.State :=
  ArraySearch.ordinary deny (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def reader := FunctionDispatch.Effects.provide ops 32

def prototype : Object := (Arrays.build (some 0) 0 []).put
  (key "constructor") (.data (.object arrayCtor) true false true)
def ctor := GeneratorMeta.fn 1 "Array" 1 [GeneratorMeta.link arrayProto false]
def global := 7
def target := 9
def fn := key "af"
def root : Object := {prototype := some 0}
def initial : Realm :=
  let h := ArrayScripts.initial.setNode arrayProto prototype
  ((h.setNode arrayCtor ctor).allocate root).2
def declared := (FunctionNew.ordinary initial "af" 0).2
def bound := declared.setNode global (root.put fn (TopLevel.varProperty (.object target)))

def Declared :=
  declared.node target = some (FunctionNew.ordinaryFunction "af" 0 8) ∧
  GlobalVar.FunctionBound global deny declared fn target bound ∧
  Get deny bound global fn (.object global) 1 (.normal (.object target),bound)

theorem named : Declared :=
  ⟨rfl,GlobalVar.functionBound _ rfl,get_iff.mpr rfl⟩

inductive Input where
  | direct (named : Bool) (count : Nat) (args : List Nat)
  | call (args : List Nat)
  | apply (xs : List (Option Nat))
  deriving Repr, Lean.ToExpr

def Input.lead : Input → Nat
  | .direct _ n _ => n
  | _ => 0

def Input.store : Input → Realm
  | .direct false n _ => (FunctionNew.ordinary initial "" n).2
  | .apply xs =>
    let a := Arrays.build (some arrayProto) xs.length (xs.map (Option.map num))
    (ArrayScripts.allocate bound a).2
  | _ => bound

def Input.self : Input → V
  | .direct .. => .undef
  | _ => .primitive .null

def Input.request : Input → Request
  | .direct _ _ xs | .call xs => .call (xs.map num)
  | .apply _ => .apply (.object 10)

/-- The direct form receives its evaluated list. In the two forwarding
forms the built-in reads thisArg separately and supplies a list. -/
def Input.collect (a : Input) :=
  FunctionDispatch.collect reader a.store a.request

def Input.Provided (a : Input) (xs : List V) (h : Realm) :=
  a.collect = some (.normal xs,h) ∧
  match a with
  | .direct false n vs =>
    h.node target = some (FunctionNew.ordinaryFunction "" n 8) ∧ xs = vs.map num
  | .direct true _ vs | .call vs => Declared ∧ xs = vs.map num
  | .apply _ => Declared ∧ FunctionDispatch.Effects.Collected ops a.store 10 32 xs h

theorem provided (ok : Input.collect a = some (.normal xs,h)) : a.Provided xs h := by
  refine ⟨ok,?_⟩
  cases a with
  | direct namedFn n vs =>
    change some (Completion.normal (vs.map num),Input.store (.direct namedFn n vs)) = some (Completion.normal xs,h) at ok
    cases ok
    cases namedFn with
    | false => exact ⟨rfl,rfl⟩
    | true => exact ⟨named,rfl⟩
  | call vs =>
    change some (Completion.normal (vs.map num),bound) = some (Completion.normal xs,h) at ok
    cases ok
    exact ⟨named,rfl⟩
  | apply slots => exact ⟨named,FunctionDispatch.Effects.collected_iff.mp ok⟩

def receive (strict : Bool) (arg : V) : V :=
  if strict then arg else .object global

def frame (strict : Bool) (f : ObjectId) (arg : V) (xs : List V) :
    CallTarget.Frame :=
  ⟨f,some (receive strict arg),xs,none⟩

def invoke (strict : Bool) (count : Nat) : FunctionDispatch.Invoke ArrayScripts.State :=
  fun h f arg xs =>
    let e := frame strict f arg xs
    let ys := e.args.drop count
    if ys.length ≤ Arrays.maxLength then
      some (.normal (.object h.nodes.length),packed h ys)
    else none

def enabled (_ : Realm) (i : ObjectId) := decide (i = target)
def Entered (strict : Bool) (a : Input) (xs : List V) (h : Realm) :=
  let ys := xs.drop a.lead
  let result := (Completion.normal (Objects.Value.object h.nodes.length), packed h ys)
  a.Provided xs h ∧
  (frame strict target a.self xs).receiver = some (receive strict a.self) ∧
  (frame strict target a.self xs).newTarget = none ∧
  Captured h a.lead xs ys h.nodes.length result.2 ∧
  invoke strict a.lead h target a.self xs = some result ∧
  (match a with
  | .direct .. => True
  | _ => FunctionDispatch.run enabled reader (invoke strict a.lead) a.store
      a.self a.request (.object target) = some result)

theorem entered (strict : Bool) (ok : Input.collect a = some (.normal xs,h))
    (small : (xs.drop a.lead).length ≤ Arrays.maxLength) :
    Entered strict a xs h := by
  have called : invoke strict a.lead h target a.self xs =
      some (.normal (.object h.nodes.length),packed h (xs.drop a.lead)) :=
    ite_eq_left small
  refine ⟨provided ok,rfl,rfl,capture h a.lead xs small,called,?_⟩
  cases a with
  | direct => exact True.intro
  | call | apply =>
    exact (FunctionDispatch.callable (show enabled _ target = true from rfl)).mpr
      (.called ok called)

theorem elision :
    let a := Input.apply [some 3,none,some 4]
    a.Provided [num 3,.undef,num 4] a.store ∧
    Arrays.slot [some (num 3),none,some (num 4)] 1 = none ∧
    (object [num 3,.undef,num 4]).own (indexKey 1) = some (.fresh .undef) :=
  ⟨provided rfl,rfl,rfl⟩

end JsProof.Test262.RestArguments
