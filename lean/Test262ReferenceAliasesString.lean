import Test262ReferenceAliasesEffects

/-!
For this new String call, ToString receives the primitive text test and the built-in prototype is unchanged. The ordinary wrapper contains the four code units and the original string data. Both += and == perform ToPrimitive with the default hint. The latter can be true if the suffix is empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceAliases
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)

open Objects.Conversion

namespace StringCase

def before := put (put ObjectBox.initial "item" .undef) "itemRef" .undef
def base := ascii "test"
def id := before.nodes.length
def wrapper : Object :=
  {prototype := some Brand.string.prototype,
   properties := Objects.Assign.stringEntries 0 base ++ [(lengthKey,.data (num 4) false false false)]}
def allocated : World :=
  let t := (before.allocate wrapper).2
  ObjectBox.record {t with extra := ObjectBox.remember t.extra id (text base)}
    (.convert .construct (text base) (.normal id))

def shared := put (put allocated "item" (.object id)) "itemRef" (.object id)
def after (suffix : Text) := put shared "item" (text (base ++ suffix))

def prepare : Option World := do
  guard (ObjectBox.read before Brand.string.ctor (key "prototype") =
    some (.object Brand.string.prototype))
  let (v,h) ← ObjectBox.applyObject before .construct (text base)
  let t := put h "item" v
  pure (put t "itemRef" (← ObjectBox.lookup t "item"))

def assign (h : World) (suffix : Text) : Option World := do
  let x ← ObjectBox.lookup h "item"
  let (.normal next,t) ← Compound.calculate .add h x (text suffix) | none
  pure (put t "item" next)

def equal (h : World) : Option (Bool × World) := do
  let left ← ObjectBox.lookup h "item"
  let right ← ObjectBox.lookup h "itemRef"
  let (.normal v,t) ← Exotic.run Compound.conversion Compound.arithmetic.symbol h none right | none
  pure (← ObjectBox.primitiveEqual left v,t)

theorem created :
    ObjectBox.Applied before .construct (text base) (.object id) allocated ∧
    prepare = some shared ∧
    ObjectBox.read shared id (key "valueOf") = some (.object Brand.string.method) ∧
    Compound.valueOf shared (.object Brand.string.method) (.object id) [] =
      some (.normal (text base),shared) :=
  ⟨ObjectBox.apply_iff.mp rfl,rfl,rfl,rfl⟩

theorem appended (suffix : Text) :
    Objects.Compound.Calculated Compound.arithmetic .add shared (.object id) (text suffix)
      (.normal (text (base ++ suffix)),shared) ∧
    assign shared suffix = some (after suffix) ∧
    ObjectBox.lookup (after suffix) "item" = some (text (base ++ suffix)) ∧
    ObjectBox.lookup (after suffix) "itemRef" = some (.object id) ∧
    ObjectBox.wrapped (after suffix) id = some (text base) ∧
    (after suffix).nodes = shared.nodes :=
  ⟨Objects.Compound.calculate_iff.mp rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compared (suffix : Text) :
    Exotic.Converts Compound.conversion Compound.arithmetic.symbol (after suffix) none (.object id)
      (.normal (text base),after suffix) ∧
    equal (after suffix) = some (decide (base ++ suffix = base),after suffix) := by
  refine ⟨Exotic.run_iff.mp rfl,?_⟩
  change some (decide (text (base ++ suffix) = text base),after suffix) = _
  by_cases same : base ++ suffix = base
  · rw [decide_eq_true same,same,decide_eq_true rfl]
  · have diff : text (base ++ suffix) ≠ text base := by
      intro eq
      exact same (Values.Datum.text.inj (Objects.Value.primitive.inj eq))
    rw [decide_eq_false diff,decide_eq_false same]

theorem different (u : Nat) (us : Text) :
    equal (after (u::us)) = some (false,after (u::us)) := by
  have apart : base ++ (u::us) ≠ base := by
    intro same
    have lengths := congrArg List.length same
    rw [List.length_append,List.length_cons] at lengths
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos _)) lengths
  rw [(compared _).2,decide_eq_false apart]

theorem empty : equal (after []) = some (true,after []) := rfl

end StringCase

end JsProof.Test262.ReferenceAliases
