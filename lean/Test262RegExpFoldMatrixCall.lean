import ObjectRegExpFoldArray
import Test262RegExpUnicodeExec
import Test262StringCodesNumeric

/-! The helper calls new RegExp on a primitive string and the fixed
flags iu. Both bodies use the previously characterized one-character
predicate. Inputs here are fresh and no callback observes object
identities. Use the actual exec method and its match array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldMatrix
open Objects
open Values (Text Number)
open RegExpSimple (Edition fold)
open RegExpRunPlus (Matches Scalars Scalar pattern subject restored allocation)
open RegExpUnicode (units)
open StringScripts (World)
open RegExpUnicodeExec (initial primitive invoke invoked Invoked)
open RegExpSteps (ops)

def fresh (e : Edition) (c : Nat) (xs : Text) :=
  RegExpCursor.create ⟨pattern e c xs,[105,117]⟩ initial

theorem primitiveText (h : World) (ok : Text.Representable s) :
    Strings.toText ops.strings h (primitive s) = some (.normal s,h) := by
  have a : ops.strings.codec.asText (primitive s) = some (.normal s) := by
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left (Strings.allowed_iff.mpr ok)]
  change Option.map (fun t => (t,h)) (ops.strings.codec.asText (primitive s)) = _
  rw [a]
  rfl

theorem called (v : Scalars (c :: cs)) (small : (c :: cs).length ≤ 16)
    (ok : Matches e c (c :: cs)) :
    let xs := c :: cs
    let (rx,h) := fresh e c xs
    let (i,t) := allocation .ecma2025 ops.arrayPrototype xs h
    invoke .ecma2025 rx h (subject xs) = some (.normal (some i),t) := by
  let xs := c :: cs
  let rx := (fresh e c xs).1
  let h := (fresh e c xs).2
  change invoke .ecma2025 rx h (subject xs) = _
  have method : (RegExpUnicodeExec.method rx).check h = true := rfl
  rw [invoke,ite_eq_left method,RegExpUnicodeExec.call,primitiveText _ (RegExpRunPlus.size _ v small)]
  change RegExpUnicode.run .ecma2025 ops (pattern e c xs) h rx.id (subject xs) = _
  rw [RegExpUnicode.run,ite_eq_left (RegExpRunPlus.allowed v small)]
  exact RegExpRunPlus.publish .ecma2025 ops h rx.id .posZero ok v

def Observed (e : Edition) (c : Nat) (xs : Text) :=
  let (rx,h) := fresh e c xs
  initial.node rx.id = none ∧ h.node rx.id = some StringFlags.literal ∧
    rx.code = pattern e c xs ∧
    ∃ (i : ObjectId) (t : World), Invoked .ecma2025 rx h (subject xs) (.normal (some i),t) ∧
      RegExpUnicode.exec ops rx.slots h (.object rx.id) (primitive (subject xs)) =
        some (Completion.normal (some i),t) ∧
      h.node i = none ∧ ∃ o : Object, t.node i = some o ∧
        o.own Assign.lengthKey = some (Arrays.lengthDesc 1 true) ∧
        o.own RegExpExec.zeroKey = some (Descriptor.fresh (Value.primitive (.text (units xs))))

theorem observed (v : Scalars (c :: cs)) (small : (c :: cs).length ≤ 16)
    (ok : Matches e c (c :: cs)) : Observed e c (c :: cs) := by
  let xs := c :: cs
  let rx := (fresh e c xs).1
  let h := (fresh e c xs).2
  let pair := allocation .ecma2025 ops.arrayPrototype xs h
  obtain ⟨freshRx,node,code⟩ := RegExpCursor.allocated ⟨pattern e c xs,[105,117]⟩ initial
  have accepted : Invoked .ecma2025 rx h (subject xs) (.normal (some pair.1),pair.2) :=
    invoked (called v small ok)
  exact ⟨freshRx,node,code,pair.1,pair.2,accepted,
    (RegExpUnicodeExec.ordinary rx h (subject xs)).symm.trans
      (RegExpUnicodeExec.call_iff.mpr accepted.2),
    RegExpRunPlus.compare .ecma2025 ops.arrayPrototype h v⟩

theorem point (valid : Scalar c) :
    StringCodes.Fragment (Number.ofNat c) .points (Text.encode c) := by
  apply StringCodes.Fragment.encoded _ valid.1
  rw [NumberOps.Exact,NumberOps.numerator,
    Number.natural_exact (Nat.le_trans (Nat.le_of_lt valid.1) (by decide))]
  change some (Int.ofNat (c * 2^1074)) = _
  rfl

inductive Joined : Text → Text → Prop where
  | empty : Joined [] []
  | more : StringCodes.Fragment (Number.ofNat c) .points s →
    Joined cs t → Joined (c :: cs) (s ++ t)

theorem joined (ok : Scalars xs) : Joined xs (units xs) := by
  induction xs with
  | nil => exact .empty
  | cons c cs ih =>
    exact .more (point (ok c (.head _))) (ih (fun n mem => ok n (.tail c mem)))

end JsProof.Test262.RegExpFoldMatrix
