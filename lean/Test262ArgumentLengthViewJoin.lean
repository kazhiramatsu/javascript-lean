import Test262ArgumentLengthViewForward

/-! The argument at index one remains present. Array.prototype.toString delegates to the newly assigned join method, and the shorter length prevents any conversion of the second argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLengthView
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def shortened (strict : Bool) (y : V) := changed strict [num 1,y] 1

theorem still_there (strict y) :
    getFrom (shortened strict y) (indexKey 1) y :=
  readIndex strict [num 1,y] 1 1 (show 2 ≤ Arrays.maxLength from by decide) (by decide)

def joined (strict y) :=
  (shortened strict y).put ArrayJoin.joinKey (.fresh (.object joinId))

theorem assigned (strict y) :
    Objects.set inert (heap (shortened strict y)) subject ArrayJoin.joinKey (.object joinId)
      (.object subject) 2 = some (.normal true,heap (joined strict y)) := by
  have absent : (shortened strict y).own ArrayJoin.joinKey = none := by
    rw [shortened,(applied ..).frame.2.2 _ (by decide)]
    rfl
  have extensible : (shortened strict y).extensible = true := (applied ..).frame.2.1
  apply set_iff.mp
  exact ⟨_,.parent rfl absent (inherited ..) (.missing rfl rfl rfl),
    .absent (.create rfl absent extensible)⟩

def nativeText (h : Store) : V → Option (Outcome Unit Text)
  | .primitive (.text s) => some (.normal s,h)
  | .primitive (.number x) =>
    if x = .ofNat 1 then some (.normal [49],h) else none
  | _ => none

theorem decimal_one :
    NumberText.render (.ofNat 1) = some [49] := by rfl'

def toStringOps : ArrayJoin.Ops Unit := ⟨ops,nativeText⟩

def dispatch : ArrayJoin.Dispatch Unit where
  base := ops
  callable _ v := decide (v = .object joinId)
  intrinsic := .object 7
  call h fn self args := do
    guard (fn = .object joinId ∧ args = [])
    let out ← ArrayJoin.invoke toStringOps h self .undef 1
    return Outcome.map (fun s => .primitive (.text s)) out

theorem stringified (strict y) :
    let h := heap (joined strict y)
    ArrayJoin.Stringifies dispatch h (.object subject) (.normal (.primitive (.text [49])),h) := by
  let h := heap (joined strict y)
  have hm : ArrayJoin.measure toStringOps h subject = some (.normal 1,h) := by
    have own : (joined strict y).own lengthKey = some (Arguments.size 1) := by
      rw [joined,Object.own_put_other _ (by decide)]
      exact overwritten ..
    have sized : toStringOps.base.get h subject lengthKey = some (.normal (num 1),h) :=
      fetched.mpr (lookup own)
    rw [ArrayJoin.length_read sized]
    rfl
  have head : (joined strict y).own (indexKey 0) = some (.fresh (num 1)) := by
    rw [joined,Object.own_put_other _ (by decide)]
    exact index strict [num 1,y] 1 0 (show 2 ≤ Arrays.maxLength from by decide) (by decide)
  have steps : ArrayJoin.Executes toStringOps h (.object subject) .undef (.normal [49],h) 1 := by
    refine .ready (p:=⟨subject,1,[44]⟩) (t:=h) ?_ ?_
    · rw [ArrayJoin.before_separator (i:=subject) (t:=h) rfl hm]
      rfl
    · refine .more (b:=[49]) (t:=h) (by decide) ?_ (.done (by decide))
      apply ArrayJoin.advance_iff.mpr
      refine ⟨[],[49],rfl,?_,rfl⟩
      exact ArrayJoin.read_normal.mpr ⟨num 1,h,fetched.mpr (lookup head),rfl⟩
  have run := ArrayJoin.invoke_iff.mpr ⟨_,steps,Nat.le_refl _⟩
  refine .dispatch (i:=subject) (t:=h) (u:=h) (method:=.object joinId) rfl ?_ ?_
  · exact fetched.mpr (lookup (Object.own_put _ _ (.fresh (.object joinId))))
  · change (ArrayJoin.invoke toStringOps h (.object subject) .undef 1).bind _ = _
    rw [run]
    rfl

end JsProof.Test262.ArgumentLengthView
