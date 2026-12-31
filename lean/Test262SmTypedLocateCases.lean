import Test262SmTypedLocateQuery

/-!
Check the exact row order, all guards and every enabled query independently for each backing type. The constructor filter treats shared wrappers by their native base.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedLocate
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii)
open TypedArrays (Element)
open ByteConversions (Column)
open TypedArrayStates (target targetId)
open TypedArrayBrands (Entry)
open TypedArrayIndex (Snapshot)
open SmTypedMethods (Method Header Rejected Trap trapped installed)
open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot approve)
open SmTypedPoisonBuffer (trap)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster order)
open SmTypedData (floating selected)
open DataViews (SmallFloat History Admits Update replay)

-- The two filtered loops use lexical constructor bindings. The first
-- and third loops use the var binding and an explicit conditional.
inductive Route where
  | direct | number | integer | guarded | omitted | explicit
  | half | single | double
  deriving DecidableEq, Lean.ToExpr

def Route.filtered : Route → Bool
  | .half | .single | .double => true
  | _ => false

def Route.active (e : Element) : Route → Bool
  | .number => floating e
  | .integer => !floating e
  | .half => floating e && decide (e.bytes = 2)
  | .single => floating e && decide (e.bytes = 4)
  | .double => floating e && decide (e.bytes ≠ 2 ∧ e.bytes ≠ 4)
  | _ => true

structure Item where
  route : Route
  query : Query
  deriving Lean.ToExpr

def Item.check (last : Bool) (it : Item) :=
  allowed it.query.arg && order.all (fun e =>
    !(it.route.active e) || it.query.test last e)

structure Valid (last : Bool) (it : Item) : Prop where
  ready : Permitted it.query.arg
  query : ∀ e ∈ order, it.route.active e = true → it.query.test last e = true

theorem check_iff : Item.check last it = true ↔ Valid last it := by
  rw [Item.check,Bool.and_eq_true,allowed_iff,Values.checked_all]
  constructor
  · intro ok
    refine ⟨ok.1,fun e member active => ?_⟩
    have check := ok.2 e member
    rw [active] at check
    exact check
  · intro ok
    refine ⟨ok.ready,fun e member => ?_⟩
    cases branch : it.route.active e with
    | false => rfl
    | true => exact ok.query e member branch

structure Block where
  arity : Nat
  rows : List Item
  message : Text
  wide : Nat
  deriving Lean.ToExpr

def basics : List Route :=
  [.direct,.direct,.direct,.direct,.direct,.number,.number,.number,.integer,.integer,.integer,
   .direct,.direct,.direct,.direct,.direct,.direct,.guarded]
def addon (last : Bool) : List Route := if last then [.omitted,.explicit] else []
def decimal : List Route := [.half,.half,.single,.single,.double]
def shape (last : Bool) : List Route := basics ++ addon last ++ decimal

def metadata (last : Bool) (b : Block) :=
  decide (b.arity = (entry last).arity ∧ b.rows.map Item.route = shape last ∧ b.wide = 8)

def valid (last : Bool) (b : Block) := metadata last b && b.rows.all (Item.check last)

structure Qualified (last : Bool) (b : Block) : Prop where
  arity : b.arity = (entry last).arity
  order : b.rows.map Item.route = shape last
  wide : b.wide = 8
  valid : ∀ it ∈ b.rows, Valid last it

theorem valid_iff : valid last b = true ↔ Qualified last b := by
  rw [valid,Bool.and_eq_true,metadata,decide_eq_true_eq,Values.checked_all]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,fun _ hit => check_iff.mp (h.2 _ hit)⟩,
    fun h => ⟨⟨h.arity,h.order,h.wide⟩,fun _ hit => check_iff.mpr (h.valid _ hit)⟩⟩

def AdmitsQuery (last : Bool) (c : Ctor) (msg : Text) (it : Item) :=
  it.route.active c.element = true →
    Found last c it.query ∧ (it.route = .guarded → Guarded last c it.query msg)

theorem run_item (mem : c ∈ roster .any) (ok : Valid last it) :
    AdmitsQuery last c msg it := by
  intro active
  have call := found mem ok.ready (ok.query _ (SmTypedClone.numeric mem).1 active)
  exact ⟨call,fun _ => guard_call call msg⟩

def Section (b : Block) (last filtered : Bool) (c : Ctor) :=
  ∀ it ∈ b.rows, it.route.filtered = filtered → AdmitsQuery last c b.message it

structure Outer (b : Block) (last : Bool) (c : Ctor) : Prop where
  surface : Header (entry last) c
  arity : HarnessSelf.equal (num (entry last).arity) (num b.arity) = true
  test : Objects.ArrayCallback.DenseFilter.keep SmTypedFilter.classify c.value = floating c.element
  queries : Section b last false c
  denied : Rejected (entry last) c

theorem outer (ok : Qualified last b) (mem : c ∈ roster .any) : Outer b last c := by
  refine ⟨(method last).header _,?_,(SmTypedFilter.classifies mem).trans (SmTypedData.selected_base mem),
    fun it hit _ => run_item mem (ok.valid _ hit),(method last).rejected mem⟩
  rw [ok.arity];exact (HarnessSelf.same_iff ..).mpr rfl

structure Filtered (b : Block) (last : Bool) (c : Ctor) : Prop where
  inherited : SmTypedShell.Bound c
  width : c.element.bytes ≠ 2 → c.element.bytes ≠ 4 →
    HarnessSelf.equal (num c.element.bytes) (num b.wide) = true
  replies : Section b last true c

theorem filtered (ok : Qualified last b) (chosen : c ∈ selected) : Filtered b last c := by
  obtain ⟨mem,kind⟩ := SmTypedData.selected_mem chosen
  refine ⟨SmTypedShell.bound _,fun notHalf notSingle => ?_,
    fun it hit _ => run_item mem (ok.valid _ hit)⟩
  rw [ok.wide]
  cases e : c.element <;> rw [e] at kind notHalf notSingle
  all_goals first | exact False.elim (notHalf rfl) | exact False.elim (notSingle rfl) |
    exact (HarnessSelf.same_iff ..).mpr rfl | exact False.elim ((by decide : ¬ _) kind)

end JsProof.Test262.SmTypedLocate
