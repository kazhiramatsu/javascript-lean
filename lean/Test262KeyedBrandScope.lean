import Test262KeyedBrandSyntax

/-!
Allocation identities and later method bodies cannot affect a failed
slot check. A concrete realization is provided for each accepted receiver
form. The universal result quantifies over other realizations, even with
unrelated additional objects or a different allocation order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedBrand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Method Slots slot enter)
open GeneratorMeta (Reader)

def Item.Realizes (slots : Slots) (v : V) : Item → Prop
  | .literal d => v = .primitive d
  | .symbol => ∃ i, v = .symbol i
  | .fresh k => ∃ i, v = .object i ∧ slots i = some k
  | .array | .ordinary | .callback | .proto _ => ∃ i, v = .object i ∧ slots i = none

theorem Item.inhabited (item : Item) : ∃ slots v, Realizes slots v item := by
  cases item with
  | literal d => exact ⟨fun _ => none,_,rfl⟩
  | symbol => exact ⟨fun _ => none,_,0,rfl⟩
  | fresh k => exact ⟨fun _ => some k,_,0,rfl,rfl⟩
  | _ => exact ⟨fun _ => none,_,0,rfl,rfl⟩

theorem Item.classified {slots : Slots} {v : V} {item : Item}
    (realized : Realizes slots v item) : slot slots v = item.brand := by
  cases item with
  | literal d => cases realized;rfl
  | symbol => obtain ⟨_,rfl⟩ := realized;rfl
  | _ => obtain ⟨_,rfl,seen⟩ := realized;exact seen

def Blocks (kind : Brand) (item : Item) :=
  ∀ slots v, Item.Realizes slots v item → ∀ (h : Heap Unit)
    (next : ObjectId → Option (Outcome Unit V)), enter slots kind v h next = some (.typeError,h)

theorem blocks_iff {kind : Brand} {item : Item} : Blocks kind item ↔ item.brand ≠ some kind := by
  constructor
  · intro all same
    obtain ⟨slots,v,realized⟩ := item.inhabited
    have no := Keyed.before_iff.mp (all slots v realized ⟨[],()⟩)
    exact no (Keyed.has_slot_iff.mp ((Item.classified realized).trans same))
  · intro bad _ _ realized _ _
    exact Keyed.before_body fun ok => bad ((Item.classified realized).symm.trans ok)

theorem Blocks.every_state {kind : Brand} {item : Item} (ok : Blocks kind item)
    {slots : Slots} {v : V} (actual : Item.Realizes slots v item) {S A : Type} (h : Heap S)
    (body : ObjectId → Option (Outcome S A)) : enter slots kind v h body = some (.typeError,h) :=
  Keyed.before_body fun eq => blocks_iff.mp ok ((Item.classified actual).symm.trans eq)

def emptySize (slots : Slots) (kind : Brand) (v : V) (h : Heap Unit) :=
  enter slots kind v h (fun _ => some (.normal (num 0),h))

def Works (kind : Brand) :=
  ∀ slots v, Item.Realizes slots v (.fresh kind) →
    ∀ h, emptySize slots kind v h = some (.normal (num 0),h)

theorem works (kind : Brand) : Works kind := by
  rintro slots v ⟨i,rfl,yes⟩ h
  exact Keyed.accepted yes

structure Env where
  instances : List Declaration := []
  getter : Option Brand := none

def Env.declare (e : Env) (d : Declaration) : Env :=
  {e with instances := d::e.instances}

def Env.extend (e : Env) : Option Declaration → Env
  | some d => e.declare d
  | none => e

def Env.lookup (e : Env) (name : String) :=
  (e.instances.find? fun d => decide (d.name = name)).map Declaration.kind

def origin (e : Env) : Source → Option (Brand × Method)
  | .proto k m => some (k,m)
  | .inherited x m => do return (← e.lookup x,m)
  | .getter => do return (← e.getter,.size)

def resolve (e : Env) (s : Source) : Option Brand := do
  let (k,m) ← origin e s
  guard (m.supported k)
  return k

def Resolved (e : Env) (s : Source) (k : Brand) :=
  ∃ m, origin e s = some (k,m) ∧ m.supported k = true

def validate (e : Env) (c : Claim) : Option Unit := do
  let k ← resolve (e.extend c.localVar) c.source
  guard (decide (c.receiver.brand ≠ some k))

def Rejected (e : Env) (c : Claim) :=
  ∃ k, Resolved (e.extend c.localVar) c.source k ∧ Blocks k c.receiver

variable {e : Env} {s : Source} {k : Brand} {c : Claim}

theorem resolve_iff : resolve e s = some k ↔ Resolved e s k := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,fromWhere,ok⟩ := unpack ok
    obtain ⟨_,existsMethod,done⟩ := unpack ok
    cases done
    exact ⟨_,fromWhere,guarded existsMethod⟩
  · rintro ⟨_,fromWhere,yes⟩
    exact repack fromWhere (repack (x := ()) (by rw [yes];rfl) rfl)

theorem validate_iff : validate e c = some () ↔ Rejected e c := by
  constructor
  · intro ok
    obtain ⟨_,found,bad⟩ := unpack ok
    exact ⟨_,resolve_iff.mp found,blocks_iff.mpr (of_decide_eq_true (guarded bad))⟩
  · rintro ⟨_,found,bad⟩
    exact repack (resolve_iff.mpr found) (by rw [decide_eq_true (blocks_iff.mp bad)];rfl)
end JsProof.Test262.KeyedBrand
