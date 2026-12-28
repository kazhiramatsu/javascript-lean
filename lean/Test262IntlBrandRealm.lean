import Test262IntlBrandData

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

/- Realm projection shared by all tests. The initial script constructs
   no initialized instance. The constructor and its prototype are
   both ordinary unbranded receivers for purposes of this check. -/
def r : Realm := ⟨6,7,8,9,0,fun i => i == 7 || i == 9 || i == 10 || i == 3 || i == 4 || i == 5⟩
def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def method (i : ObjectId) := Descriptor.data (.object i) true false true
def plain : Object := {prototype := some r.objectProto}
def function : Object := {prototype := some 5}

def base (s : Site) (holder : Object) : Heap Unit := ⟨[
  {}, {prototype := some 0,properties := [(Assign.lengthKey,Arrays.lengthDesc 0 true),
    (key "values",method 3),(iteratorKey,method 3)]},
  plain.put (key "next") (method 4),function,function,
  plain.put (key "call") (method 10),
  plain.put (key s.owner) (method r.ctor),
  function.put (key "prototype") (.data (.object r.holder) false false false),
  holder,function,function],()⟩

def initial (s : Site) := base s (plain.put (key s.name) (s.field r.function))
def ready (s : Site) := prepare r s (initial s)
def descriptor : ObjectId := 11

theorem captures {s : Site} (accessor : s.getter = true) :
    (initial s).node descriptor = none ∧
    (ready s).node descriptor = some (IntrinsicOwn.materialize r.objectProto
      (TemporalGetter.field r.function)) := by
  rw [ready,prepare,ite_eq_left accessor]
  exact ⟨rfl,rfl⟩

theorem live (s : Site) : Live r s (initial s) :=
  ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,Object.own_put _ _ _⟩,
    ⟨_,rfl,Object.own_put _ _ _⟩,rfl⟩

theorem absent {s : Site} (strict : Bool) (guarded : s.guarded = true) :
    IntrinsicOwn.getOwnDescriptor (base s plain) r.holder r.objectProto (key s.name) =
      some (.normal .undef,base s plain) ∧
      IntlGetter.Constant strict {} (key "propdesc") .undef ∧
      IntlGetter.Form.ifGetter.enters .undef = false :=
  (skips (r := r) (s := s) (h := base s plain) (o := plain) strict guarded rfl rfl).2

def empty : Intl.Slots := fun _ _ => false

theorem noSlot (owner : String) (x : V) : Intl.initialized empty owner x = false := by
  cases x <;> rfl

theorem distinct (w : Symbols.Constant) : Symbols.firstFree ≠ w.id :=
  Ne.symm (Nat.ne_of_lt (Symbols.below w))

/- Call evaluation reads the descriptor on each iteration. A missing
   descriptor cannot be counted as a TypeError inside the target. -/
def loads (s : Site) (h : Heap Unit) : Bool :=
  (if s.getter then decide (Indexed.read h descriptor IntrinsicOwn.Part.getter.key =
    some (.object r.function)) else true) &&
  decide (Indexed.read h r.function (key "call") = some (.object 10))

def Loaded (s : Site) (h : Heap Unit) : Prop :=
  ∀ call : Calls Unit,
    (s.getter = true → Get call h descriptor IntrinsicOwn.Part.getter.key (.object descriptor)
      h.nodes.length (.normal (.object r.function),h)) ∧
    Get call h r.function (key "call") (.object r.function) h.nodes.length (.normal (.object 10),h)

theorem loaded {s h} (ok : loads s h = true) : Loaded s h := by
  rw [loads,Bool.and_eq_true] at ok
  intro call
  refine ⟨fun g => ?_,Indexed.get_data (of_decide_eq_true ok.2) call⟩
  have read := ok.1
  rw [ite_eq_left g] at read
  exact Indexed.get_data (of_decide_eq_true read) call

end JsProof.Test262.IntlBrand
