import Test262RegExpTraceAccess
import ObjectJSONSetupMachine

/-! The receiver and species constructor are ordinary object literals.
There are no constructor results in the expected data. Each construction
installs the splitter and closes its flags getter over the actual flags
argument. The output is serialized by the common JSON.stringify rules. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpSplitTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

def receiver : Object :=
  {prototype := some 0, properties := [(key "constructor",via 12),(flagsKey,via 8)]}

def sTag := Symbols.Constant.species.id

def beginRow (d : Input) : Option World := do
  let h ← setup d receiver
  return h.setNode holder {prototype := some 0,properties := [(.symbol sTag,via 13)]}

def construct (h : World) (id pattern : ObjectId) (f : Text) :
    Option (Outcome State RegExpMatchAll.Matcher) := do
  if id = constructorId then
    let t := note (.create pattern f) h
    let u := t.setNode splitter {prototype := some 0,properties := cursorFields}
    return (.normal ⟨splitter,none,none⟩,{u with extra.sticky := f})
  else none

theorem create_event (h : World) {id : ObjectId} (pattern : ObjectId) (f : Text) (m : RegExpMatchAll.Matcher)
    (t : World) (ok : construct h id pattern f = some (.normal m,t)) :
    id = constructorId ∧ m.id = splitter ∧
    t.extra.history = .create pattern f :: h.extra.history ∧ t.extra.sticky = f := by
  unfold construct at ok
  split at ok
  next yes => cases ok; exact ⟨yes,rfl,rfl,rfl⟩
  · cases ok

def species : SpeciesConstructor.Ops State :=
  ⟨17,sTag,getter,4,fun _ i => i == constructorId⟩

def ops : RegExpSplit.Ops State :=
  ⟨⟨species,strings,17,setter,0,construct⟩,fun _ => exec,arrayProto,
    fun s => s.length * 2 + 2,16⟩

def observe (h : World) : Objects.Value → Text → Option (Outcome State Objects.Value)
  | .object i,k => Objects.get getter h i (.string k) (.object i) 4
  | _,_ => none

def length (h : World) (i : ObjectId) : Option (Outcome State Nat) := do
  let (.normal (.primitive (.number n)),t) ← observe h (.object i) [108,101,110,103,116,104]
    | none
  return (.normal (ArraySearch.toLength (ArraySearch.truncate n)),t)

def json (id : ObjectId) : JSONSetup.Ops State :=
  ⟨⟨observe,fun _ => false,fun _ _ _ _ => none,fun h i =>
    if i == id then some (.normal (.value (.object i)),h) else none,
    fun h i => if i == id then some (.normal true,h) else none,length,
    fun _ _ => none,NumberText.render⟩,fun _ _ => none,fun _ _ => none⟩

def split (d : Input) (h : World) :=
  RegExpSplit.run ops h (.object original) (str d.target) .undef

def encode (h : World) (id : ObjectId) :=
  JSONSetup.run (json id) 2 0 h (.object id) .undef .undef

theorem encoded {h t : World} {id : ObjectId} {out : Text}
    (ok : encode h id = some (.normal (some out),t)) :
    JSONSetup.Run (json id) 2 0 h (.object id) .undef .undef (.normal (some out),t) :=
  JSONSetup.run_iff.mp ok

end JsProof.Test262.RegExpSplitTrace
