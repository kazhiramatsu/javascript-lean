import ObjectRegExpGroupOrder

/-! Build the numbered and named views of each pair from one
allocation. The two fresh containers are not observable until all
pair allocations finish. Keep their pending descriptors separately.
A skipped name still contributes its own numbered array element. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGroupPositions
open Values (Text)
open RegExpNames (Names)
open RegExpIndices (Span Item item)
open Assign (indexKey)

structure Pending (S : Type) where
  heap : Heap S
  array : Object
  groups : Object

variable {S : Type} {x y z : Pending S} {state : RegExpTracks.State}

def add (proto : ObjectId) (s : Text) (x : Pending S) (i : Nat)
    (name : Option Text) (span : Option Span) : Option (Pending S) := do
  let (v,u) ← item proto s x.heap span
  let a := x.array.put (indexKey i) (.fresh v)
  return ⟨u,a,install x.groups name v⟩

structure Added (proto : ObjectId) (s : Text) (x : Pending S) (i : Nat)
    (name : Option Text) (span : Option Span) (v : Value) (y : Pending S) : Prop where
  pair : Item proto s x.heap span v y.heap
  data : y.array = x.array.put (indexKey i) (.fresh v)
  field : y.groups = install x.groups name v
  numbered : y.array.own (indexKey i) = some (.fresh v)
  named : ∀ k, masked x.groups name = some k → y.groups.own (.string k) = some (.fresh v)
  skipped : masked x.groups name = none → y.groups = x.groups

theorem add_iff :
    add proto s x i label span = some y ↔ ∃ v, Added proto s x i label span v y := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    refine ⟨v,RegExpIndices.item_iff.mp made,rfl,rfl,Object.own_put ..,?_,?_⟩
    · intro k visible
      dsimp only
      rw [install,visible]
      exact Object.own_put ..
    · intro absent
      dsimp only
      rw [install,absent]
  · rintro ⟨v,done⟩
    rw [add,RegExpIndices.item_iff.mpr done.pair]
    cases y
    have data := done.data
    have field := done.field
    dsimp only at data field
    rw [data,field]
    rfl

theorem Added.same_pair (ok : Added proto s x i label (some r) v y)
    (visible : masked x.groups label = some k) :
    ∃ j, x.heap.node j = none ∧ y.heap.node j = some (RegExpIndices.pair proto r) ∧
      y.array.own (indexKey i) = some (.fresh (.object j)) ∧
      y.groups.own (.string k) = some (.fresh (.object j)) := by
  cases ok.pair with
  | pair valid made fresh ready =>
    exact ⟨_,fresh,ready,ok.numbered,ok.named k visible⟩

theorem Added.missing (ok : Added proto s x i label none v y)
    (visible : masked x.groups label = some k) :
    y.heap = x.heap ∧ y.array.own (indexKey i) = some (.fresh .undef) ∧
      y.groups.own (.string k) = some (.fresh .undef) := by
  have eq : (Value.undef,x.heap) = (v,y.heap) :=
    Option.some.inj (RegExpIndices.item_iff.mpr ok.pair)
  have val : Value.undef = v := congrArg Prod.fst eq
  rw [val]
  exact ⟨congrArg Prod.snd eq.symm,ok.numbered,ok.named k visible⟩

def fill (proto : ObjectId) (s : Text) (a : RegExpTracks.State) :
    Names → Nat → Pending S → Option (Pending S)
  | [],_,b => some b
  | name :: ns,i,b => do
    let t ← add proto s b i name (a.slot i)
    fill proto s a ns (i+1) t

inductive Filled (proto : ObjectId) (s : Text) (a : RegExpTracks.State) :
    Names → Nat → Pending S → Pending S → Prop where
  | nil : Filled proto s a [] i b b
  | cons : Added proto s b i name (a.slot i) v t → Filled proto s a ns (i+1) t u →
      Filled proto s a (name :: ns) i b u

theorem fill_iff : fill proto s state ns i x = some z ↔ Filled proto s state ns i x z := by
  constructor
  · induction ns generalizing x i with
    | nil => intro ok;cases ok;exact .nil
    | cons k ns ih =>
      rw [fill]
      intro ok
      obtain ⟨_,made,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,entry⟩ := add_iff.mp made
      exact .cons entry (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons entry _ ih => rw [fill,add_iff.mpr ⟨_,entry⟩];exact ih

theorem Filled.layout (ok : Filled proto s state ns i x z) :
    z.groups.creationOrder = order ns x.groups.creationOrder ∧
      z.groups.prototype = x.groups.prototype := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | @cons b i name v t ns u entry _ ih =>
    rw [ih.1,ih.2,entry.field,unchanged]
    cases name with
    | none => exact ⟨rfl,rfl⟩
    | some k => rw [pair_write,order];exact ⟨rfl,rfl⟩

end JsProof.Objects.RegExpGroupPositions
