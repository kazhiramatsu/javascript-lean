import ObjectIntlCanonicalResult
import ObjectIntlFilterRealm

/-!
A non-string primitive other than null or undefined supplies a
fresh ToObject wrapper. Its length lookup reaches the appropriate
prototype. Two successful writes to Number.prototype later change
both length and the first element seen through the NaN wrapper.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Box
open Values (Number Text)
open Filter (State Memory before prototypes remember)
open Assign (lengthKey indexKey)
open Locales (text)

inductive Primitive where
  | truth (b : Bool)
  | number (n : Number)
  | symbol (i : SymbolId)
  deriving Repr, Lean.ToExpr

def Primitive.value : Primitive → Value
  | .truth b => .primitive (.flag b)
  | .number n => .primitive (.number n)
  | .symbol i => .symbol i

def calls := Filter.calls .plain
def properties : ArraySearch.Ops State :=
  {Filter.ops .plain with
    get := fun h i k => get calls h i k (.object i) 3
    has := fun h i k => (search h i k 3).map fun result => (.normal result.isSome,h)}

def ops : Ops State where
  indexed := properties
  strings := ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,
    ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,11,fun _ _ => none⟩
  locale := fun _ _ => none
  arrayProto := 5
  rangeProto := 2

def boxed (h : Memory) (p : Primitive) : Memory :=
  { (h.allocate {prototype := prototypes p.value}).2 with
    extra := remember h.extra h.nodes.length p.value }

def element (a : Text) :=
  before.setNode 3 (Filter.record.put (indexKey 0) (.fresh (text a)))
def one := ArrayCallback.indexValue 1
def changed (a : Text) :=
  (element a).setNode 3 (((Filter.record.put (indexKey 0) (.fresh (text a)))).put lengthKey (.fresh one))

theorem undefined (self : Value) :
    run ops before self .undef = some (normal 5 before []) :=
  (created 5 before (tags:=[]) (by decide)).returned

structure Empty (p : Primitive) : Prop where
  wrapped : ArraySearch.toObject properties before p.value = some (.normal 10,boxed before p)
  payload : (boxed before p).extra.slot = some (10,p.value)
  notFound : Get calls (boxed before p) 10 lengthKey (.object 10) 3 (.normal .undef,boxed before p)
  request : collectInput ops before p.value = some (.normal [],boxed before p)
  returned : Created 5 (boxed before p) []
  result : ∀ self, run ops before self p.value = some (normal 5 (boxed before p) [])

theorem empty (p : Primitive) : Empty p := by
  have input : collectInput ops before p.value = some (.normal [],boxed before p) := by cases p <;> rfl
  have done := success input (by decide)
  exact ⟨(by cases p <;> rfl),rfl,(by cases p <;> exact get_iff.mpr rfl),input,done.1,done.2⟩

def ready (a : Text) := boxed (changed a) (.number .nan)

structure Inherited (a name : Text) : Prop where
  putIndex : Set calls before 3 (indexKey 0) (text a) (.object 3) 2 (.normal true,element a)
  putLength : Set calls (element a) 3 lengthKey one (.object 3) 2 (.normal true,changed a)
  wrapped : ArraySearch.toObject properties (changed a) (.primitive (.number .nan)) =
    some (.normal 10,ready a)
  length : Get calls (ready a) 10 lengthKey (.object 10) 3 (.normal one,ready a)
  first : Get calls (ready a) 10 (indexKey 0) (.object 10) 3 (.normal (text a),ready a)
  seen : Traversed ops 10 (ready a) (.normal [name],ready a)
  returned : Created 5 (ready a) [name]
  result : ∀ self, run ops (changed a) self (.primitive (.number .nan)) = some (normal 5 (ready a) [name])

theorem inherited {a name} (ok : canonical a = some name) : Inherited a name := by
  have len : ops.indexed.get (ready a) 10 lengthKey = some (.normal one,ready a) := rfl
  have step : Checks ops 10 0 [] (ready a) (.normal [name],ready a) := by
    refine .normal (a:=true) (t:=ready a) rfl ?_
    change Gets ops 10 0 [] (ready a) _
    exact .normal (a:=text a) (t:=ready a) rfl
      (.normal (primitive _ ok) (.addTag ok (accepted ok)))
  have numeric : Strings.Coerced ops.strings (ready a) one .number ops.strings.codec.asNumber
      (.normal (.ofNat 1),ready a) := Strings.coerce_iff.mp (by rfl)
  have path : Traversed ops 10 (ready a) (.normal [name],ready a) := by
    refine .normal len (.normal numeric ?_)
    rw [ArraySearch.length_nat (n:=1) (by decide),Visited]
    exact .normal step rfl
  have input : collectInput ops (changed a) (.primitive (.number .nan)) =
      some (.normal [name],ready a) := scan_iff.mpr path
  have done := success input (by change 1 ≤ Arrays.maxLength; decide)
  exact ⟨set_iff.mpr rfl,set_iff.mpr rfl,rfl,get_iff.mpr len,get_iff.mpr rfl,path,done.1,done.2⟩

end JsProof.Objects.Intl.Canonical.Box
