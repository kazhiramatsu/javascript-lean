import Test262StringSplitSequenceGate

/-! Assign the first result before reading the log and checking its
contents. Later expression statements evaluate the subject and its
split property, allocate the pattern, dispatch @@split and compare
the actual dense array against a distinct expected array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)

def factory : Arrays.Factory State := ⟨some RegExpSteps.ops.arrayPrototype,fun _ st => st⟩
def values (xs : List Datum) := xs.map Objects.Value.primitive

def checkArray (h : World) (a : ObjectId) (xs : List Datum) : Option World := do
  let (b,u) ← Enumerate.create factory h (values xs)
  let pair := RegExpArray.Pair.mk b a
  guard (decide (a ≠ b) && decide (xs.length ≤ Arrays.maxLength) &&
    RegExpArray.compare u pair Assign.lengthKey &&
    RegExpExecArguments.read u a Assign.lengthKey (.number (.ofNat xs.length)) &&
    RegExpArray.loop u pair 0 xs.length)
  return u

def ComparedTo (h : World) (a : ObjectId) (xs : List Datum) (u : World) :=
  ∃ b, a ≠ b ∧ Enumerate.Created factory h (values xs) b u ∧
    RegExpArray.Compared u ⟨b,a⟩ Assign.lengthKey ∧
    RegExpExecArguments.Saw u a Assign.lengthKey (.number (.ofNat xs.length)) ∧
    RegExpArray.Iterated u ⟨b,a⟩ xs.length 0

theorem compared (ok : checkArray h a xs = some u) : ComparedTo h a xs u := by
  obtain ⟨⟨b,t⟩,made,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,checks,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  obtain ⟨previous,each⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded checks)
  obtain ⟨first,size⟩ := Bool.and_eq_true_iff.mp previous
  obtain ⟨pre,both⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨diff,small⟩ := Bool.and_eq_true_iff.mp pre
  have count := RegExpExecArguments.saw size
  exact ⟨b,of_decide_eq_true diff,Enumerate.created made,RegExpArray.compared both,count,
    RegExpArray.iterated (of_decide_eq_true small) count (Nat.zero_add _) each⟩

def observe (p : Head) (i : ObjectId) : List Lookup :=
  [⟨globalId,key p.log,text p.trace⟩,⟨globalId,key p.result,.object i⟩]

def beginScript (p : Head) : Option World := do
  let (s,t) ← inputs p
  let (i,u) ← split p s t
  let w ← GlobalVar.place globalId u (key p.result) (.object i)
  guard (resolve w (observe p i))
  checkArray w i p.expected

def Began (p : Head) (out : World) :=
  ∃ s t i u w, Inputs p s t ∧ Split p s t i u ∧
    (∀ strict, GlobalVar.Placed globalId getter strict u (key p.result) (.object i) w) ∧
    Resolved w (observe p i) ∧ ComparedTo w i p.expected out

theorem began (ok : beginScript p = some out) : Began p out := by
  obtain ⟨⟨s,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,a,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp rest
  have seen := prepared ready
  exact ⟨s,t,i,u,w,seen,executed seen.separate a,GlobalVar.placed _ b,
    resolved (GeneratorMeta.guarded c),compared d⟩

structure Row where
  subject : Text
  pattern : Text
  limit : Option Nat
  expected : List Datum
  deriving Repr, Lean.ToExpr

def Row.input (r : Row) : Source := ⟨r.pattern,false,false⟩
def Row.value (r : Row) := text r.subject
def Row.bound (r : Row) : Objects.Value :=
  match r.limit with
  | none => .undef
  | some n => .primitive (.number (.ofNat n))

structure Program where
  first : Head
  rest : List Row
  deriving Repr, Lean.ToExpr

def step (h : World) (r : Row) : Option World := do
  let t ← RegExpTextSeparator.lookup h r.value
  let (p,i,u) ← RegExpTextSeparator.make r.input t
  let (a,z) ← RegExpTextSeparator.split u r.input p i r.value r.bound
  checkArray z a r.expected

def Step (h : World) (r : Row) (w : World) :=
  ∃ t p i u a z,
    StringSplit.Lookup h StringSplit.splitKey (.object methodId) r.value t ∧
    RegExpTextSeparator.Created r.input t p i u ∧
    RegExpTextSeparator.Applied u r.input p i r.value r.bound a z ∧
    ComparedTo z a r.expected w

theorem stepped (ok : step h r = some w) : Step h r w := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,fresh,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,z⟩,args,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,p,i,u,a,z,RegExpTextSeparator.looked read,RegExpTextSeparator.created fresh,
    RegExpTextSeparator.applied args,compared done⟩

end JsProof.Test262.StringSplitSequence
