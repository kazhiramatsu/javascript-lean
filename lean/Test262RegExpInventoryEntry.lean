import Test262RegExpSourceRealm
import Test262RegExpLiveCursor
import Test262RegExpArrowScan

/-! Each property has its own built-in accessor identity. Extracting
its descriptor creates a fresh ordinary object without executing any
of the accessors or consulting their RegExp receiver requirements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpInventory
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open IntrinsicOwn (Part Fresh Reads getOwnDescriptor)
open RegExpFlags (Flag)
open RegExpLiveCursor (safe)
open StringFlags (prototype reading)
open RegExpMatch (resolve Resolved resolved)

inductive Target where
  | source
  | flags
  | field (f : Flag)
  deriving Lean.ToExpr, DecidableEq

def Target.key : Target → Key
  | .source => RegExpConstructor.sourceKey
  | .flags => Strings.Protocol.flags
  | .field f => f.key

def Target.getter : Target → ObjectId
  | .source => RegExpSource.fn
  | .flags => StringFlags.accessor
  | .field f => reading f

def Target.descriptor (x : Target) : Descriptor := .accessor (some x.getter) none false true

def targets : List Target := .source :: .flags :: RegExpFlags.order.map Target.field

def target (s : Text) := targets.find? fun x => decide (x.key = .string s)

theorem decoded (x : Target) :
    (match x.key with | .string s => target s | _ => none) = some x := by
  cases x with
  | field f => cases f <;> rfl
  | source | flags => rfl

def byGetter (i : ObjectId) := targets.find? fun x => x.getter == i

theorem found (x : Target) : byGetter x.getter = some x := by
  cases x with
  | field f => cases f <;> rfl
  | source | flags => rfl

theorem distinct {x y : Target} (same : x.getter = y.getter) : x = y := by
  have h := found x
  rw [same,found] at h
  exact (Option.some.inj h).symm

def extract (h : World) (x : Target) : Option (ObjectId × World) := do
  let o ← h.node prototype
  if resolve h RegExpSource.lookup && decide (o.own x.key = some x.descriptor)
  then some (h.allocate (IntrinsicOwn.materialize 0 x.descriptor))
  else none

structure Extracted (h : World) (x : Target) (j : ObjectId) (t : World) : Prop where
  lookup : Resolved h RegExpSource.lookup
  property : ∃ o, h.node prototype = some o ∧ o.own x.key = some x.descriptor
  result : getOwnDescriptor h prototype 0 x.key = some (.normal (.object j),t)
  fresh : Fresh h t 0 j x.descriptor
  getter : Reads t j Part.getter.key (.object x.getter)

theorem extracted (ok : extract h x = some (j,t)) : Extracted h x j t := by
  unfold extract at ok
  obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next checked =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checked
    have own := of_decide_eq_true b
    have fresh := IntrinsicOwn.created h 0 x.descriptor
    have eq := Option.some.inj done
    refine ⟨resolved a,⟨o,node,own⟩,?_,?_,?_⟩
    · rw [getOwnDescriptor,node]
      change some (IntrinsicOwn.fromDescriptor h 0 (o.own x.key)) = _
      rw [own,IntrinsicOwn.fromDescriptor,eq]
    · rw [eq] at fresh
      exact fresh
    · rw [eq] at fresh
      exact fresh.read (f := .getter) rfl
  next => cases done

end JsProof.Test262.RegExpInventory
