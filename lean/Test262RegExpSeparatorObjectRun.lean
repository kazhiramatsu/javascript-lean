import Test262RegExpSeparatorObjectCall

/-! The error from OrdinaryToPrimitive is a fresh TypeError. A
regexp thrown by the hook instead is already an object, and is
not replaced at catch time. Check instanceof from the caught object
through the inherited function method and its prototype chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
namespace JsProof.Test262.RegExpSeparatorObject
open Objects
open Values (Number)
open StringScripts (World proto getter)
open RegExpNumberSplit (receiver prepare Numeric prepared Borrowed)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpTextSeparator (Created make)
open RegExpIterator (globalId)
open PrimitiveHome (key)

inductive Family where
  | typeError
  | regexp
  deriving Lean.ToExpr

def Family.ctor : Family → ObjectId
  | .typeError => errCtor
  | .regexp => StringMatchIterator.ctor

def Family.origin : Family → ObjectId
  | .typeError => errProto
  | .regexp => StringFlags.prototype

def Family.name : Family → String
  | .typeError => "TypeError"
  | .regexp => "RegExp"

def path (f : Family) : List Lookup :=
  [⟨globalId,key f.name,.object f.ctor⟩,⟨f.ctor,instanceKey,.object hasInstance⟩,
   ⟨f.ctor,RegExpConstructor.protoKey,.object f.origin⟩]

def exception (m : Method) : ObjectId × World :=
  if m.throws then (fresh,after) else after.allocate (proto errProto)

inductive Caught : Objects.Completion (List Values.Text) → ObjectId → World → Prop where
  | same : Caught (.throwValue (.object fresh)) fresh after
  | newError : after.allocate (proto errProto) = (i,h) →
      after.node i = none → h.node i = some (proto errProto) → Caught .typeError i h

theorem caught (m : Method) : Caught (failure m) (exception m).1 (exception m).2 := by
  unfold failure exception
  cases m.throws with
  | false => exact .newError rfl (after.allocate_fresh _) (after.node_allocate _)
  | true => exact .same

def observe (m : Method) (f : Family) : Option Bool := do
  let c := exception m
  if resolve c.2 (path f) then Lineage.contains c.2 c.1 f.origin else none

def Observed (m : Method) (f : Family) (b : Bool) :=
  ∃ i h, Caught (failure m) i h ∧ Resolved h (path f) ∧
    (b = true ↔ Reach h i f.origin)

theorem observed (ok : observe m f = some b) : Observed m f b := by
  dsimp only [observe] at ok
  split at ok
  next path => exact ⟨_,_,caught m,resolved path,Lineage.contains_iff ok⟩
  next => cases ok

theorem distinction (m : Method) :
    observe m .regexp = some m.throws ∧ observe m .typeError = some (!m.throws) := by
  unfold observe exception
  cases m.throws <;> exact ⟨rfl,rfl⟩

structure Program where
  numeric : RoundMV.Literal
  method : Method
  target : Family
  expected : Bool
  deriving Lean.ToExpr

def check (a : Program) :=
  (prepare a.numeric).isSome && (make a.method.source assigned).isSome &&
    decide (observe a.method a.target = some a.expected)

def Delivered (m : Method) (n : Number) :=
  Borrowed built assigned ∧
    Get getter assigned 10 StringSplit.splitKey (receiver n) 3
      (.normal (.object RegExpTextSeparator.methodId),assigned) ∧
    Strings.Protocol.Executed .es2025 (protocol m) (gate n) assigned (.normal none,assigned) ∧
    (∃ p r, Created m.source assigned p fresh r ∧ r.heap = after) ∧
    Conversion.Ordinary (ops m).conversion assigned owner .string (failure m,after) ∧
    Strings.SplitOrder.Executed RegExpSplit.uint (ops m) assigned (receiver n) sep .undef
      (trace m n) (failure m)

theorem delivered (ok : Valid m) (number : prepare l = some n) : Delivered m n := by
  obtain ⟨p,i,r,made,_,eq⟩ := invoked ok
  have id : i = fresh := by
    obtain ⟨_,allocated,_⟩ := made.allocated
    exact (congrArg Prod.fst allocated).symm
  subst i
  exact ⟨(ready n).1,(ready n).2.1,dispatched m n,⟨p,r,made,eq.symm⟩,
    ordinary ok,split_error ok number⟩

def Verified (a : Program) :=
  ∃ n, Numeric a.numeric n ∧ Delivered a.method n ∧ Observed a.method a.target a.expected

theorem verified (ok : check a = true) : Verified a := by
  obtain ⟨both,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numeric,pattern⟩ := Bool.and_eq_true_iff.mp both
  cases value : prepare a.numeric with
  | none => rw [value] at numeric;cases numeric
  | some n => exact ⟨n,prepared value,delivered (valid pattern) value,observed (of_decide_eq_true seen)⟩

end JsProof.Test262.RegExpSeparatorObject
