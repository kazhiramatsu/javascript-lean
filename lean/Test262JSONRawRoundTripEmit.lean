import Test262JSONRawRoundTripParse

/-! The replacer calls JSON.rawJSON only for a BigInt. Its actual
result is processed by SerializeJSONProperty's raw slot branch. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawRoundTrip
open Objects
open Objects.JSONRaw (Registry State)
open Objects.Assign (bind_some_iff)
open Objects.Reviver (Through)
open GeneratorMeta (V ascii)
open Values (Text)

def substitute (s : State) : V → Option (Outcome Registry V)
  | .primitive (.big z) => do
    let .made i t ← JSONRaw.invoke s (.plain (.big z)) | none
    return (.normal (.object i),t)
  | v => some (.normal v,s)

def applyReplacer (fn : ObjectId) (s : State) (target : ObjectId) (_ : V) :
    List V → Option (Outcome Registry V)
  | [.primitive (.text _),v] => if fn = target then substitute s v else none
  | _ => none

def api (fn : ObjectId) (start : State) : JSONSetup.Ops Registry :=
  { JSONRawWrite.ops start with writer :=
    { JSONRawWrite.writer start with
      callable := fun i => decide (i = fn)
      call := applyReplacer fn }}

theorem unchanged (fn holder i : ObjectId) (s start : State) (key : Text) :
    (api fn start).writer.call s fn (.object holder)
      [.primitive (.text key),.object i] = some (.normal (.object i),s) := by
  dsimp only [api]
  rw [applyReplacer,ite_eq_left rfl]
  rfl

theorem integer_source {s z i t} (ok : JSONRaw.invoke s (.plain (.big z)) =
    some (.made i t)) :
    ∃ xs, BigIntRadix.Spells 10 z xs ∧ JSONRaw.Valid xs ∧
      Objects.JSONRaw.unbox t i = some (.normal (.raw xs),t) := by
  obtain ⟨xs,cast,valid,_,brand,node⟩ := JSONRaw.source ok
  refine ⟨xs,?_,valid,Objects.JSONRaw.unboxes brand node⟩
  cases cast with
  | plain converted =>
    cases converted with
    | integer good => exact good
    | standard impossible => cases impossible

theorem emits_integer {s t start : State} {fn holder i z k fuel}
    {frame : JSONWrite.Frame}
    (filter : frame.settings.filter = .call fn)
    (found : (api fn start).writer.getV s (.object holder) k =
      some (.normal (.primitive (.big z)),s))
    (made : JSONRaw.invoke s (.plain (.big z)) = some (.made i t)) :
    ∃ xs, BigIntRadix.Spells 10 z xs ∧ JSONRaw.Valid xs ∧
      (xs.length ≤ 9007199254740991 →
        JSONWrite.Trace (api fn start).writer (fuel+1) frame s holder k (.normal (some xs),t)) := by
  obtain ⟨xs,digits,valid,raw⟩ := integer_source made
  refine ⟨xs,digits,valid,?_⟩
  intro small
  apply Objects.JSONRaw.verbatim small
  rw [JSONWrite.Prepare,filter]
  refine Through.normal found ?_
  refine Through.normal (a := Objects.Value.primitive (.big z)) (h := s) ?_ ?_
  · simp only [JSONWrite.Hook,JSONWrite.possibleHook]
    refine Through.normal (a := Objects.Value.undef) (h := s) ?_ ?_
    · rw [Reviver.Fact]
      change JSONWriteHeap.read s (.primitive (.big z)) JSONWrite.field = _
      rw [JSONWriteHeap.read,ite_eq_left rfl]
    · rfl
  · refine Through.normal (a := Objects.Value.object i) (h := t) ?_ ?_
    · rw [JSONWrite.Replace,Reviver.Fact]
      dsimp only [api]
      rw [applyReplacer,ite_eq_left rfl,substitute,made]
      rfl
    · exact raw

def closure := JSONRaw.initial.allocate (Reviver.fresh 0)

def record (name : String) (z : Int) : JSONRawWrite.Expr :=
  .record [(ascii name,.plain (.big z))]

def serialize (name : String) (z : Int) : Option (Outcome Registry (Option Text)) := do
  let (v,t) ← JSONRawWrite.eval 2 closure.2 (record name z)
  JSONSetup.run (api closure.1 t) 4 0 t v (.object closure.1) .undef

def Serialized (name : String) (z : Int) (xs : Text) :=
  ∃ v t u, JSONRawWrite.eval 2 closure.2 (record name z) = some (v,t) ∧
    Objects.JSONRaw.Grows closure.2 t ∧
    JSONSetup.Run (api closure.1 t) 4 0 t v (.object closure.1) .undef (.normal (some xs),u)

theorem serialized {name z xs u}
    (ok : serialize name z = some (.normal (some xs),u)) : Serialized name z xs := by
  unfold serialize at ok
  obtain ⟨⟨v,t⟩,read,last⟩ := bind_some_iff.mp ok
  exact ⟨v,t,u,read,JSONRawWrite.grows 2 _ _ _ _ (Objects.JSONRaw.empty _) read,
    JSONSetup.run_iff.mp last⟩

end JsProof.Test262.JSONRawRoundTrip
