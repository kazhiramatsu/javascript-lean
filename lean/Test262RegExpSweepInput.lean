import Test262RegExpSweepWhile
import ObjectStringEntries
import ObjectCompoundBinary

/-! Inputs are string literals or a single addition of two literals.
Both ToPrimitive steps are inert. The final length read observes the
string wrapper's own non-writable, non-enumerable length property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpSteps (ops)
open RegExpCore (Class)
open RegExpModifier (Source)
open Objects.RegExpSweep (count)

inductive Input where
  | direct (value : Text)
  | add (left right : Text)
  deriving Lean.ToExpr

def Input.value : Input → Text
  | .direct s => s
  | .add a b => a ++ b

def arithmetic : Compound.Arithmetic State where
  conversion := ops.strings.conversion
  symbol := Symbols.Constant.toPrimitive.id
  numeric := fun _ => none
  compute
    | .add,.primitive (.text a),.primitive (.text b) =>
      if Strings.allowed (a++b) then some (.normal (text (a++b))) else none
    | _,_,_ => none

def Input.Evaluated (h : World) : Input → Text → Prop
  | .direct s,r => s = r
  | .add a b,r => Compound.Calculated arithmetic .add h (text a) (text b) (.normal (text r),h)

theorem Input.evaluated {t : Input} (ok : Strings.allowed t.value = true) (h : World) :
    Input.Evaluated h t t.value := by
  cases t with
  | direct => rfl
  | add a b =>
    apply Compound.calculate_iff.mp
    change (if Strings.allowed (a++b) then some (Objects.Completion.normal (text (a++b)))
      else none).map (fun r => (r,h)) = _
    change Strings.allowed (a++b) = true at ok
    rw [ite_eq_left ok]
    rfl

def Length (s : Text) (h : World) :=
  ∀ proto, ∃ o, Assign.wrapper proto (text s) = some o ∧
    o.own Assign.lengthKey = some (.data (num s.length) false false false) ∧
    Get ops.getter (h.allocate o).2 h.nodes.length Assign.lengthKey (text s) 1
      (.normal (num s.length),(h.allocate o).2)

theorem length (s : Text) (ok : Strings.allowed s = true) (size : s.length ≤ Arrays.maxLength)
    (h : World) : Length s h := by
  intro proto
  obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp ok
  have yes : s.length ≤ 4294967295 ∧ s.all (fun u => u < 65536) = true := ⟨size,valid⟩
  let box := StringIndex.material 0 s (StringIndex.base (proto (text s)) s)
  have make : Assign.wrapper proto (text s) = some box := by
    unfold text Assign.wrapper
    rw [ite_eq_left yes];rfl
  have own : box.own Assign.lengthKey =
      some (.data (num s.length) false false false) := by
    rw [StringIndex.wrapper make]
    rfl
  exact ⟨box,make,own,_,.own (h.node_allocate box) own,.data⟩

structure Trial where
  source : Source
  classes : Class
  input : Input
  deriving Lean.ToExpr

def Trial.valid (t : Trial) (g : Bool) :=
  compiled t.source t.classes g && Strings.allowed t.input.value &&
    decide (t.input.value.length ≤ Arrays.maxLength)

def Trial.Enabled (t : Trial) (g : Bool) :=
  compiled t.source t.classes g = true ∧ Strings.allowed t.input.value = true ∧
    t.input.value.length ≤ Arrays.maxLength

theorem Trial.enabled {t : Trial} (ok : t.valid g = true) : Trial.Enabled t g := by
  obtain ⟨both,size⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨compile,valid⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨compile,valid,of_decide_eq_true size⟩

def Trial.test (t : Trial) (g : Bool) :=
  t.valid g && decide (count t.classes t.input.value = if g then t.input.value.length else 0)

theorem Trial.tested {t : Trial} (ok : t.test g = true) :
    t.Enabled g ∧ count t.classes t.input.value = if g then t.input.value.length else 0 :=
  ⟨Trial.enabled (Bool.and_eq_true_iff.mp ok).1,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩

end JsProof.Test262.RegExpSweep
