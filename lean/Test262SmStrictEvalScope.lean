import Test262SmStrictEvalRead

/-!
Eval declaration instantiation and typeof for an initially absent x. The enclosing function variable record and the inner eval record have distinct identities. Projecting away the temporary eval frame changes visibility, never the global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictBehavior (Row Request Model Verified)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff)
open EvalCells (Store)
open Objects.Compound


open EvalCells (Scope inside enter gate instantiate destination owner context localFrame
  localId evalId writeVar)

-- Each returns predicate invocation starts without a variable named x.
def frame (m : Bool) := if m then evalId else localId

def assigned (m : Bool) (v : Option V) : Store :=
  ({} : Store).bind (frame m) "x" v

def value (m : Bool) (n : Nat) := assigned m (some (num n))
def kind (m : Bool) := if m then str "undefined" else str "number"

inductive TypeOf (s : Store) (scope : Scope) : V → Prop
  | numeric : Env.Resolves (context "x") s.heap scope (.normal (some r),s.heap) →
    Env.read (context "x") s.heap (some r) = some (.normal (r,num n),s.heap) →
    TypeOf s scope (str "number")
  | absent : Env.Resolves (context "x") s.heap scope (.normal none,s.heap) →
    TypeOf s scope (str "undefined")

structure Bound (m : Bool) (n : Nat) (s : Store) : Prop where
  checked : gate true true m {} "x" none = .ready (destination true true m)
  destinationId : owner (destination true true m) = .frame (frame m)
  declare : instantiate (destination true true m) {} "x" none = some (assigned m none)
  write : writeVar (assigned m none) (destination true true m) "x" (num n) = some s
  resulting : EvalCells.fetch ⟨frame m,"x"⟩ s.memory = some ⟨num n,true⟩
  script : s.script = EvalCells.realm
  seen : TypeOf s (enter true inside) (str "number")
  outside : TypeOf s inside (kind m)
  absentGlobal : TypeOf s EvalCells.top (str "undefined")

theorem visible (m : Bool) (n : Nat) : Bound m n (value m n) := by
  have inEval : TypeOf (value m n) (enter true inside) (str "number") := by
    refine .numeric (r:=.frame (frame m)) (n:=n) (Env.resolve_iff.mp ?_) ?_
    · cases m <;> rfl
    · cases m <;> rfl
  have caller : TypeOf (value m n) inside (kind m) := by
    cases m with
    | true => exact .absent (Env.resolve_iff.mp rfl)
    | false => exact .numeric (r:=localFrame) (n:=n) (Env.resolve_iff.mp rfl) rfl
  refine ⟨?_,?_,?_,?_,?_,rfl,inEval,caller,.absent (Env.resolve_iff.mp ?_)⟩ <;>
    cases m <;> rfl

theorem isolated (n : Nat) :
    let s := value true n
    s.script = EvalCells.realm ∧
    ∀ i x, i ≠ evalId → EvalCells.fetch ⟨i,x⟩ s.memory = none := by
  refine ⟨rfl,fun i x ne => ?_⟩
  exact EvalCells.frame (k:=⟨evalId,"x"⟩) (j:=⟨i,x⟩)
    (fun eq => ne (congrArg EvalCells.Location.frame eq)) ⟨num n,true⟩ []

theorem affects_caller (n : Nat) :
    EvalCells.fetch ⟨localId,"x"⟩ (value false n).memory = some ⟨num n,true⟩ ∧
    EvalCells.fetch ⟨localId,"x"⟩ (value true n).memory = none := ⟨rfl,rfl⟩

end JsProof.Test262.SmStrictEval
