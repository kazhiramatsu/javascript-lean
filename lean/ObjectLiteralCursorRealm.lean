import ObjectLiteralCursorState
import ObjectRegExpReplace
import ObjectRegExpUnitDispatch

/-! A projected intrinsic realm for a global regexp without any other
flags. The only property slots used are a writable lastIndex, inherited
exec, flags, the individual flag accessors and the replacement method.
Getter calls use the regexp as receiver. The exec bridge checks its own
identity and the exact argument list before invoking the core machine. -/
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

def getters := RegExpFlags.order.zipIdx 5

def proto : Object :=
  { prototype := some 14
    properties :=
      [(RegExpExec.execKey,.data (.object 2) true false true),
       (Protocol.flags,.accessor (some 4) none false true),
       (.symbol 0,.data (.object 13) true false true)] ++
      getters.map fun p => (p.1.key,.accessor (some p.2) none false true) }

def function : Object := {prototype := some 15}

def realm : List Object :=
  [proto,function,{prototype := some 14},function] ++
    List.replicate 8 function ++ [function,{}, {prototype := some 14}]

def matchSlot : RegExpFlags.Slots := fun i => if i = 0 then some [103] else none

variable {S : Type}

def heap (n : Nat) (tail : List Object) (extra : S) :=
  frame (some 1) n (realm ++ tail) extra

def getFlag : Calls S := fun fn receiver _ h =>
  match getters.find? (fun g => decide (g.2 = fn)) with
  | some g => (RegExpFlags.has 1 matchSlot g.1 receiver,h)
  | none => (.typeError,h)

def base : RegExpExec.Ops S where
  strings := ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,
    ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,1,fun _ _ => none⟩
  getter := getFlag
  setter := fun _ _ _ h => (.typeError,h)
  fuel := 2
  branded := fun _ i => decide (i = 0)
  builtin := fun _ _ _ => none

def builtin (q : Text) (h : Heap S) (r : ObjectId) (s : Text) :=
  if r = 0 then RegExpCore.run (engine base 3) (code q) h r s else some (.typeError,h)

def invoke (q : Text) (h : Heap S) : Value → Value → List Value → Option (Outcome S Value)
  | .object 2,.object r,[.primitive (.text s)] => RegExpUnit.expose (builtin q h r s)
  | _,_,_ => none

def route (q : Text) : RegExpExec.Ops S :=
  { base with
    strings := {base.strings with conversion := {base.strings.conversion with
      callable := fun _ f => decide (f = .object 2 ∨ f = .object 13),call := invoke q}}
    builtin := builtin q }

theorem enabled (q : Text) : 0 < (route (S := S) q).fuel := by exact Nat.succ_pos _

variable {q s : Text} {extra : S} {n : Nat} {xs : List Object}

theorem accessed : RegExpFlags.Accessed (getFlag (S := S)) 4 2 (heap n xs extra)
    0 Protocol.flags (.normal (.primitive (.text [103])),heap n xs extra) :=
  RegExpFlags.access_iff.mp rfl

theorem dispatched {out : Outcome S (Option ObjectId)}
    (step : Executed (engine base 3) (code q) (heap n xs extra) 0 s out) :
    RegExpExec.Executes (route q) (heap n xs extra) 0 s out := by
  apply RegExpExec.run_iff.mp
  have get : RegExpExec.get (route q) (heap n xs extra) 0 RegExpExec.execKey =
      some (.normal (.object 2),heap n xs extra) := rfl
  rw [RegExpExec.run,get]
  change RegExpExec.dispatch (route q) 0 s (.object 2) (heap n xs extra) = _
  rw [RegExpExec.dispatch,ite_eq_left (show
    (route q).strings.conversion.callable (heap n xs extra) (.object 2) = true from rfl)]
  exact (RegExpUnit.accept_exposed _).trans (RegExpCore.run_iff.mpr step)

end JsProof.Objects.LiteralCursor
