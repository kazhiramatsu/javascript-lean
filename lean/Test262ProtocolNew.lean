import Test262ProtocolSymbol
import Test262Constructors

/-! The property used by new is either on the prototype itself or
inherited by a fresh RegExp constructed from the empty pattern.
Constructor paths use bracketed labels only for table identities.
The corresponding heap read uses the real symbol and receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.ProtocolConstructor
open Objects
open ProtocolSymbols
open Objects.Strings.Protocol (Hook)
open PrimitiveHome (key)
open Values (Number)

inductive Target where
  | direct (method : Method)
  | instanceOf (binding : String) (hook : Hook)
  deriving Lean.ToExpr

def Target.method : Target → Method
  | .direct m => m
  | .instanceOf _ hook => .regexp hook

def path (m : Method) : Constructors.Path := ⟨m.root,["prototype",m.label]⟩

def Target.attempt : Target → Constructors.Attempt
  | .direct m => ⟨none,.arrow,path m,[],none⟩
  | .instanceOf name hook =>
    ⟨some ⟨false,name,.regexpEmpty⟩,.arrow,⟨name,[(Method.regexp hook).label]⟩,[],none⟩

theorem resolves (target : Target) (now : Number) :
    Constructors.Resolves now target.attempt.setup target.attempt.target (path target.method).names := by
  cases target with
  | direct => exact .direct
  | instanceOf name hook =>
    exact .inherited (b := ⟨false,name,.regexpEmpty⟩) (key := (Method.regexp hook).label) .regexp

theorem binds (m : Method) :
    Constructors.Binds [m.entry] (path m).names m.entry := by
  cases m with
  | iterator => rfl
  | regexp hook => cases hook <;> rfl

theorem rejection (target : Target) (now : Number) (start : Nat) :
    Constructors.EvaluateNew [target.method.entry] now target.attempt start .typeError start := by
  refine .rejects (actual := []) (resolves target now) (binds _) ?_ (Constructors.method_not_constructor _)
  cases target <;> exact Constructors.Arguments.done

def emptyPattern : Object :=
  {prototype := some 1,
   properties := [(key "lastIndex",.data (.primitive (.number .posZero)) true false false)]}

def ReadTarget (call : Calls Unit) : Target → Prop
  | .direct m => Lookup m (initial m) call
  | .instanceOf _ hook =>
    let m := Method.regexp hook
    let (i,t) := (initial m).allocate emptyPattern
    Lookup m (initial m) call ∧ (initial m).node i = none ∧ t.node i = some emptyPattern ∧
    emptyPattern.own m.property = none ∧
    Get call t i m.property (.object i) 2 (.normal (.object 2),t)

theorem read_target (call : Calls Unit) (target : Target) : ReadTarget call target := by
  cases target with
  | direct m => exact ProtocolSymbols.lookup m call
  | instanceOf name hook =>
    let m := Method.regexp hook
    have owner : (initial m).node 1 = some (holder m) := rfl
    have own : (holder m).own m.property = some (BoxedBrand.link 2) := by
      cases hook <;> rfl
    have missing : emptyPattern.own m.property = none := rfl
    have allocated := Heap.node_allocate (initial m) emptyPattern
    exact ⟨ProtocolSymbols.lookup m call,Heap.allocate_fresh _ emptyPattern,allocated,missing,
      ⟨_,.parent allocated missing rfl (.own (Heap.allocate_preserves owner _) own),.data⟩⟩

end JsProof.Test262.ProtocolConstructor
