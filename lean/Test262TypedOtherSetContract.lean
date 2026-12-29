import Test262TypedOtherSetPlaces

/-!
An assignment statement, a strict assignment inside assert.throws,
or a call to Reflect.set with an explicit receiver. A successful ordinary
assignment must be accepted in both modes. A rejected Reflect.set
returns false rather than throwing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

inductive Command where
  | assign | strictFailure | reflect (success : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Command.expects : Command → Bool
  | .assign => true
  | .strictFailure => false
  | .reflect yes => yes

def Command.chain : Command → Bool
  | .reflect .. => false
  | _ => true

def Command.Holds (ok : Bool) (v : Objects.Value) : Command → Prop
  | .assign => ok = true ∧ ∀ h : Heap Nat, strictResult v (.normal ok,h) = (.normal v,h)
  | .strictFailure => ∀ h : Heap Nat, strictResult v (.normal ok,h) = (.typeError,h)
  | .reflect yes => ok = yes

theorem Command.holds (q : Command) (v : Objects.Value) : Holds q.expects v q := by
  cases q with
  | assign => exact ⟨rfl,fun _ => rfl⟩
  | strictFailure => exact fun _ => rfl
  | reflect => rfl

inductive Observation where
  | absent | same | one | two | converted
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Recipient where
  | property (p : Place)
  | typed (two : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trial where
  doubled : Bool
  index : Index
  receiver : Recipient
  wrapper : Bool
  command : Command
  present : Bool
  expect : Observation
  extra : Option Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Trial.input (t : Trial) := if t.wrapper then boxed else tracked
def Trial.indexed (t : Trial) (current : Option Index) := current.getD t.index
def Trial.hit (t : Trial) (k : Index) := (k.hit (span t.doubled)).isSome

inductive TargetCheck (a : Snapshot) (k : Index) (x : Datum) : Bool → Prop where
  | absent : (∀ h : Heap Nat, ∀ fuel, TypedArrayIndex.Absent a h k.key fuel) →
      TargetCheck a k x false
  | present : (∀ h : Heap Nat, ∀ fuel fn this, TypedArrayIndex.fetch fn a h k.key this fuel =
      some (.normal (.primitive x),h)) → TargetCheck a k x true

variable {a : Snapshot} {e : Element} {x y : Datum} {two le : Bool}

theorem Produced.checked (done : Produced e le x y two a) (k : Index) :
    TargetCheck a k y (k.hit (span two)).isSome := by
  have seen := done.own k
  cases h : (k.hit (span two)).isSome with
  | false =>
    rw [h] at seen
    exact .absent (TypedArrayIndex.missing k.routed.2 seen)
  | true =>
    rw [h] at seen
    obtain ⟨_,ok,eq⟩ := TypedArrayIndex.descriptor_iff.mp seen
    apply TargetCheck.present
    intro heap fuel fn this
    have read := (TypedArrayIndex.present (a:=a) k.routed.2 ok heap fuel).2.2 fn this
    rw [← (Descriptor.data.inj eq).1] at read
    exact read

theorem Produced.select (done : Produced e le x y two a)
    {S : Type} (k : Index) (backend : Receiver S) (s : S) :
    TypedOtherSet.select a k.number backend s =
      if (k.hit (span two)).isSome then action (backend.own s) else .skip := by
  rw [TypedOtherSet.select,done.own]
  cases (k.hit (span two)).isSome <;> rfl

def expected (big : Bool) : Observation → Option Objects.Value
  | .same => some tracked
  | .one => some (.primitive (scalar big 1))
  | _ => none

def Place.test (big : Bool) (p : Place) (k : Key) (h : Heap Nat) (o : Observation) : Bool :=
  match o with
  | .absent =>
    if p = .proxy then decide (Proxies.own hooks h 1 k = some (.normal none,h))
    else decide (p.own k h = none)
  | _ => match expected big o with
    | none => false
    | some v => decide (p.read big k h = some (.normal v,h))

def Place.side (p : Place) (h : Heap Nat) (extra : Option Nat) : Bool :=
  match p,extra with
  | .proxy,some n => decide (h.extra = n)
  | .array,some n => decide (Objects.get (Place.calls false) h 0 Assign.lengthKey (.object 0) 1 =
      some (.normal (.primitive (.number (.ofNat n))),h))
  | .array,none | .proxy,none => false
  | _,none => true
  | _,_ => false

-- For a Proxy the missing set trap reaches the underlying object
-- while preserving proxy identity, by proxy_fallback.
def Place.prefixOK (big : Bool) (p : Place) (key : Key) : Bool :=
  !p.chain || (decide ((p.start big key).own key = none) &&
    decide ((p.start big key).prototype = some targetId))

def Place.Origin (big : Bool) (p : Place) (a : Snapshot) (key : Key) : Prop :=
  let h := p.initial big key
  let dest := if p.chain then 0 else targetId
  TypedArrayWrite.Reaches (fromView a) (fromHeap a h) key 2 dest ∧
    (p = .proxy → ∀ (regular : Proxies.Direct Nat Bool) (trapped : Proxies.Trapped Nat Bool),
      Proxies.dispatch hooks .write regular trapped h 1 = regular h 0 ∧
      Proxies.own hooks h 1 key = some (.normal (p.own key h),h))

theorem Place.origin {big : Bool} {p : Place} {k : Key}
    (identity : a.record.id = targetId) (ok : p.prefixOK big k = true) : p.Origin big a k := by
  refine ⟨?_,?_⟩
  · change TypedArrayWrite.Reaches _ _ _ 2 (if p.chain then 0 else targetId)
    cases isChain : p.chain with
    | false => rw [← identity];exact .here
    | true =>
      rw [Place.prefixOK,isChain] at ok
      obtain ⟨own,proto⟩ := Bool.and_eq_true_iff.mp ok
      refine .miss (o:=p.start big k) (parent:=targetId) ?_ rfl (of_decide_eq_true own)
        (of_decide_eq_true proto) ?_
      · change 0 ≠ a.record.id
        rw [identity];decide
      · rw [← identity];exact .here
  · intro isProxy regular trapped
    subst p
    exact ⟨proxy_fallback _ regular trapped,proxy_own _ _ _⟩
end JsProof.Test262.TypedOtherSet
