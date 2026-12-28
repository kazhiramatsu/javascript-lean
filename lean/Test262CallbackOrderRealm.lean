import Test262CallbackOrderSchedule

/-!
Build dense numeric literals in a Realm with Array.prototype.toString, join and sort installed at distinct addresses. Resolve the inherited sort method before evaluating the callback expression and validate its actual identity before producing a comparison key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

def base := SortScripts.addMethod JoinScripts.initial .sort
def method := JoinScripts.initial.nodes.length
def callback := fn ArrayScripts.functionProto "" 2

def elements (ns : List Nat) := ns.map num
def slots (ns : List Nat) := (elements ns).map some

def literal (h : Realm) (ns : List Nat) : Option (ObjectId × Realm) := do
  let obj ← Arrays.literal (some ArrayScripts.arrayProto) (slots ns)
  let (.object i,next) := ArrayScripts.allocate (SearchEffects.project h) obj | none
  pure (i,SearchEffects.merge h next)

theorem literal_heap {h ns i t} (ok : literal h ns = some (i,t)) :
    ∃ obj, h.node i = none ∧ t.node i = some obj ∧
      obj.prototype = some ArrayScripts.arrayProto ∧
      Arrays.lengthOf obj = some (ns.length,true) ∧
      ∀ k, k < Arrays.maxLength →
        obj.own (Assign.indexKey k) = (Arrays.slot (slots ns) k).map Descriptor.fresh := by
  obtain ⟨o,created,ok⟩ := unpack ok
  obtain ⟨id,value,missing,present,_⟩ := ArrayScripts.allocate_fresh (SearchEffects.project h) o
  cases alloc : ArrayScripts.allocate (SearchEffects.project h) o with
  | mk v next =>
    rw [alloc] at value present ok
    cases value
    cases ok
    obtain ⟨length,proto⟩ := Arrays.literal_length created
    simp only [slots,elements,List.length_map] at length
    exact ⟨o,missing,present,proto,length,Arrays.literal_slot created⟩

structure Setup where
  array : ObjectId
  closure : ObjectId
  heap : Realm

def setup (ns : List Nat) : Option Setup := do
  let (i,h) ← literal base ns
  let (.normal (.object actual),t) ← SearchEffects.getProperty h i (SortScripts.key .sort) | none
  guard (actual = method)
  let (j,u) := t.allocate callback
  pure ⟨i,j,u⟩

def Setup.request (s : Setup) : ArraySort.Request := ⟨.sort,.object s.array,.object s.closure⟩
def Setup.ops (s : Setup) : ArraySort.Ops State :=
  {SortScripts.resolvedOps [] with
    comparison := fun _ v => if v = .object s.closure then some (some descending) else none}

theorem bound (s : Setup) :
    s.ops.comparison s.heap s.request.comparator = some (some descending) :=
  ite_eq_left rfl

theorem prepared {s : Setup} {p t}
    (ok : ArraySort.prepare s.ops s.heap s.request = some (.normal p,t)) :
    p.key = descending ∧ p.source = s.array ∧ p.target = s.array ∧ p.method = .sort := by
  rw [ArraySort.prepare,bound] at ok
  have box : ArraySearch.toObject s.ops.range.edit.base s.heap s.request.receiver =
      some (.normal s.array,s.heap) := rfl
  dsimp only [Bind.bind,Option.bind] at ok
  rw [box] at ok
  dsimp only [Outcome.bind,Option.bind] at ok
  cases measured : ArrayEdit.measure s.ops.range.edit s.heap s.array with
  | none => rw [measured] at ok; cases ok
  | some pair =>
    rw [measured] at ok
    obtain ⟨result,u⟩ := pair
    cases result <;> cases ok
    exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallbackOrder
