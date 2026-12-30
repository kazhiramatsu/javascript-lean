import Test262SmSuperOrderMove

/-!
After changing the constructor link to Math.sin, the argument creates and throws a user-defined object. The catch checks the actual inherited constructor; no IsConstructor failure is substituted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOrder
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)
open SmSuperDispatch (Plan Error Arguments Changed update update_iff sin ops lookup)
open FunctionNew (ordinary)

def second (p : Program) : Store := TargetSuper.fresh ⟨6,some 5⟩ p.guarded 0 (after p)
def changed (p : Program) : Store :=
  -- The mutation affects only the constructor's own link.
  TargetSuper.fresh ⟨sin,some 5⟩ p.guarded 0 (after p)
def localFn (p : Program) : Store := (ordinary (changed p) p.thrower 0).2
def raised (p : Program) : Store :=
  ((localFn p).allocate (FunctionNew.Base.fresh 0 (.object 7))).2

def throwing : Arguments := fun s =>
  match FunctionNew.Base.construct deny FunctionNew.noop 0 8 s.heap.nodes.length s.heap with
  | some (.normal (.object x),u) => (.error (.raised x),{s with heap:=u})
  | _ => (.error .outside,s)

def evaluate : TryFlow.Action Store V := fun h =>
  match SuperCall.run (ops (plan 13) throwing) 13 ⟨h,none⟩ with
  | (.stopped .arguments (.raised x),s) => some (.thrown (.object x),s.heap)
  | _ => none

def check (expected : Nat) : TryFlow.Handler Store V := fun x h => do
  let .object i := x | none
  let (.normal f,t) ← Objects.get deny h i (key "constructor") x 2 | none
  guard (Properties.same f (.object expected))
  pure (.returned .undef,t)

theorem interrupts {p : Plan} {s f arg t n e}
    (read : SmSuperDispatch.lookup p s = (.ok f,s))
    (abrupt : (arg : Arguments) s = (.error e,t)) :
    SuperCall.Evaluates (ops p arg) n s (.stopped .arguments e,t) ∧
    SuperCall.run (ops p arg) n s = (.stopped .arguments e,t) :=
  let ok : SuperCall.Evaluates (ops p arg) n s (.stopped .arguments e,t) :=
    .arguments read abrupt
  ⟨ok,ok.run⟩

structure Thrown (p : Program) : Prop where
  selected : TargetSuper.extendsFrom (after p) 6 5
  mutation : Changed (second p) 13 (some sin) (changed p)
  function : (localFn p).node 15 = some (FunctionNew.ordinaryFunction p.thrower 0 14)
  before : SmSuperDispatch.lookup (plan 13) ⟨localFn p,none⟩ = (.ok sin,⟨localFn p,none⟩)
  incapable : ((plan 13).classify sin) = some false
  constructed : FunctionNew.Base.Constructed deny FunctionNew.noop 0 8 16 (localFn p)
    (.normal (.object 16),raised p)
  fresh : (localFn p).node 16 = none
  allocated : (raised p).node 16 = some (FunctionNew.Base.fresh 0 (.object 7))
  steps : SuperCall.Evaluates (ops (plan 13) throwing) 13 ⟨localFn p,none⟩
    (.stopped .arguments (.raised 16),⟨raised p,none⟩)
  constructorRead : Get deny (raised p) 16 (key "constructor") (.object 16) 2
    (.normal (.object 8),raised p)
  delivered : TryFlow.Execution .undef evaluate (some (check 8)) none (localFn p)
    (.returned .undef,raised p)

theorem inherited (p : Program) :
    Get deny (raised p) 16 (key "constructor") (.object 16) 2
      (.normal (.object 8),raised p) := by
  have old : (raised p).node 7 = some (FunctionNew.ordinaryPrototype 8) := rfl
  have made : (raised p).node 16 = some (FunctionNew.Base.fresh 0 (.object 7)) := rfl
  exact ⟨_,.parent made rfl rfl (.own old (FunctionNew.metadata 8 p.error 0 7).1),.data⟩

theorem matched (p : Program) :
    check 8 (.object 16) (raised p) = some (.returned .undef,raised p) := by
  simp only [check,get_iff.mp (inherited p)]
  rfl

theorem custom (p : Program) :
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 8 16 (localFn p)
      (.normal (.object 16),raised p) := by
  have old : (localFn p).node 8 = some (FunctionNew.ordinaryFunction p.error 0 7) := rfl
  have read : Get deny (localFn p) 8 (key "prototype") (.object 8) 16
      (.normal (.object 7),localFn p) :=
    ⟨_,.own old (FunctionNew.metadata 8 p.error 0 7).2.1,.data⟩
  exact FunctionNew.Base.returned_primitive (x:=.undef) read rfl rfl

theorem changed_ok (p : Program) :
    Changed (second p) 13 (some sin) (changed p) := update_iff.mp rfl

theorem actual_heritage (p : Program) :
    TargetSuper.extendsFrom (after p) 6 5 := TargetSuper.heritage rfl

theorem new_identity (p : Program) :
    (localFn p).node 16 = none ∧ (raised p).node 16 = some (FunctionNew.Base.fresh 0 (.object 7)) := by
  exact ⟨rfl,rfl⟩

theorem user_function (p : Program) :
    (localFn p).node 15 = some (FunctionNew.ordinaryFunction p.thrower 0 14) := rfl

theorem before_validation (p : Program) : Thrown p := by
  have read : SmSuperDispatch.lookup (plan 13) ⟨localFn p,none⟩ = (.ok sin,⟨localFn p,none⟩) := rfl
  have args : throwing ⟨localFn p,none⟩ = (.error (.raised 16),⟨raised p,none⟩) := by
    have done := FunctionNew.Base.construct_iff.mpr (custom p)
    have len : (localFn p).nodes.length = 16 := rfl
    simp only [throwing,len,done]
  have stop := interrupts (n:=13) read args
  have actual : evaluate (localFn p) = some (.thrown (.object 16),raised p) := by
    rw [evaluate,stop.2]
  exact ⟨actual_heritage p,changed_ok p,user_function p,read,rfl,
    custom p,(new_identity p).1,(new_identity p).2,stop.1,inherited p,
    TryFlow.caught (e:=.returned .undef) actual (matched p)⟩

-- If the argument had completed instead the exact same lookup would
-- have taken the non-constructor path. Its state has no error object.
theorem without_throw (p : Program) :
    SuperCall.run (ops (plan 13) (SmSuperDispatch.supplied [])) 13 ⟨localFn p,none⟩ =
      (.stopped .invalid .invalid,⟨localFn p,none⟩) ∧
    check 6 (.object 16) (raised p) = none := by
  refine ⟨rfl,?_⟩
  simp only [check,get_iff.mp (inherited p)]
  rfl

end JsProof.Test262.SmSuperOrder
