import ObjectLiteralCallbackExecution
import ObjectRegExpExecute

/-! A fresh intrinsic regexp lives at slot zero. Only lastIndex is
written. Its ordinary writable, non-enumerable and non-configurable
data property is observed by RegExpBuiltinExec. All other heap slots
are retained, including arrays allocated during earlier iterations. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCursor
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open RegExpCore (Code Executed Hit last)
open LiteralReplace (entry resume code Visits Stored)
open RegExpExec (lastKey)
open Outcome (Follows)

def slot (proto : Option ObjectId) (n : Nat) : Object :=
  {prototype := proto,
   properties := [(lastKey,.data (.primitive (.number (.ofNat n))) true false false)]}

variable {S : Type}

def frame (proto : Option ObjectId) (n : Nat) (tail : List Object) (extra : S) : Heap S :=
  ⟨slot proto n :: tail,extra⟩

def engine (ops : RegExpExec.Ops S) (arrayProto : ObjectId) : RegExpUnit.Ops S :=
  ⟨ops.strings,ops.getter,ops.setter,ops.fuel,arrayProto⟩

variable {ops : RegExpExec.Ops S} {proto : Option ObjectId} {start stop : Nat}
  {extra : S} {tail : List Object} {arr : ObjectId} {s q : Text}

theorem get_last (fuel : 0 < ops.fuel) :
    RegExpExec.Read ops (frame proto start tail extra) 0 lastKey
      (.normal (.primitive (.number (.ofNat start))),frame proto start tail extra) :=
  LiteralReplace.own_read (o := slot proto start) (w := true) (e := false) (c := false)
    fuel rfl rfl

theorem set_last (fuel : 0 < ops.fuel) :
    RegExpCore.Written (engine ops arr) 0 stop (frame proto start tail extra)
      (.normal true,frame proto stop tail extra) := by
  apply set_iff.mpr
  unfold engine
  dsimp only
  cases eq : ops.fuel with
  | zero => rw [eq] at fuel;cases fuel
  | succ k => rfl

theorem supported (room : s.length ≤ ArraySearch.limit) :
    RegExpCore.supported (code q) s = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨room,show 0 < Arrays.maxLength by decide⟩,rfl⟩

theorem reset (fuel : 0 < ops.fuel) (room : s.length ≤ ArraySearch.limit)
    (miss : (code q).Selected s (.ofNat start) none) :
    Executed (engine ops arr) (code q) (frame proto start tail extra) 0 s
      (.normal none,frame proto 0 tail extra) := by
  refine ⟨supported room,Follows.normal (get_last (start := start) fuel)
    (Follows.normal (Strings.coerce_iff.mp rfl) ⟨_,miss,?_⟩)⟩
  exact RegExpCore.reset rfl (set_last fuel) s

theorem advance (fuel : 0 < ops.fuel) (safe : stop ≤ ArraySearch.limit) (s : Text)
    (id : ObjectId) : RegExpExec.Bumped ops s false 0 id (frame proto stop tail extra)
      (.normal (some id),frame proto (RegExpExec.advance s stop false) tail extra) := by
  apply Follows.normal (get_last (start := stop) fuel)
  apply Follows.normal (Strings.coerce_iff.mp rfl)
  unfold RegExpExec.Updated RegExpExec.index
  rw [ArraySearch.length_nat safe]
  exact Follows.normal (set_last (arr := 0) (stop := RegExpExec.advance s stop false) fuel) rfl

end JsProof.Objects.LiteralCursor
