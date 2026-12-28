import Test262RegExpGuard

/-! A reusable constructor step for a pattern that the complete
context grammar compiles to one code unit with no capture. A certificate
compares the actual compiled program with this form for each subject.
The lookup facts hold on every extension of the pristine realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGlyph
open Objects
open Values (Text)
open StringFlags (Realm create)
open StringScripts (World)
open RegExpModifier (Source createRx ctorName proto initial)
open RegExpMatch (Lookup)
open RegExpIterator (globalId)
open RegExpCursor (Method)
open StringMatchIterator (ctor builtinExec)
open BoxedBrand (link)

def Frame (h : World) := ∀ i o, initial.heap.node i = some o → h.node i = some o

theorem start : Frame initial.heap := fun _ _ eq => eq

theorem Frame.grow (old : Frame h) (o : Object) : Frame (h.allocate o).2 :=
  fun i n hit => Heap.allocate_preserves (old i n hit) o

theorem name (known : Frame h) : ctorName.Read h := by
  have root := known globalId ((initial.heap.node globalId).getD {}) rfl
  exact ⟨_,.own root (d := link ctor) rfl,.data⟩

theorem prototype (known : Frame h) : proto.Read h := by
  have node := known ctor ((initial.heap.node ctor).getD {}) rfl
  exact ⟨_,.own node (d := .data (.object StringFlags.prototype) false false false) rfl,.data⟩

theorem method (known : Frame h) (fresh : h.node i = some StringFlags.literal) :
    (Method.exec.lookup i).Read h := by
  have node := known StringFlags.prototype ((initial.heap.node StringFlags.prototype).getD {}) rfl
  exact ⟨_,.parent fresh rfl rfl (.own node (d := link builtinExec) rfl),.data⟩

theorem lookup {l : Lookup} (ok : l.Read h) : l.check h = true := by
  rw [Lookup.check,StringMutation.read_iff.mpr ok]
  exact decide_eq_true rfl

def request (s : Text) : Source := ⟨⟨s,none⟩,true⟩

def literal (c : Nat) : RegExpContext.Literal :=
  ⟨⟨.basic (.one ⟨[.atom (.literal c)],false⟩),0,false,false,{}⟩,[]⟩

def valid (s : Text) (c : Nat) :=
  (Strings.allowed s && decide (c < 65536)) &&
    decide (RegExpModifier.compile (request s).x = some (literal c))

theorem create_rx {r : Realm} (known : Frame r.heap) (ok : valid s c = true) :
    createRx r (request s) = some (literal c,create r []) := by
  obtain ⟨size,compiled⟩ := Bool.and_eq_true_iff.mp ok
  have yes : RegExpModifier.canEnter r.heap (request s) = true := by
    change ((false || ctorName.check r.heap) && proto.check r.heap) &&
      (Strings.allowed s && true) = true
    rw [lookup (name known),lookup (prototype known),(Bool.and_eq_true_iff.mp size).1]
    rfl
  rw [createRx,ite_eq_left yes,of_decide_eq_true compiled]
  rfl

end JsProof.Test262.RegExpGlyph
