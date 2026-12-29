import Test262JSONMethodConvert

/-! Connect the live heap and method code to both setup and writer.
Function arguments are installed before the call. A callback can
allocate literal objects and boxes. The only new methods inside a
callback belong to a factory box, where conversion uses the live
function table. Neither a new function nor its reference may escape
as the returned serialization value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMethodHooks
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONMethodState (State Info asPlain getter)
open Objects.Assign (bind_some_iff)

def read (s : State) : V → Text → Option (Outcome Info V)
  | .object i,k => do
    if JSONStringRealm.inherited k then
      let o ← s.node i
      guard ((o.own (.string k)).isSome)
    Objects.get getter s i (.string k) (.object i) s.nodes.length
  | .primitive (.big _),k =>
    if k = JSONWrite.field then some (.normal .undef,s) else none
  | _,_ => none

def writer (start : State) : JSONWrite.Ops Info where
  getV := read
  callable := JSONStringRealm.callable (asPlain start)
  call := JSONMethodCall.call
  unbox := JSONMethodConvert.unbox
  isArray s i := JSONReviver.arrayTag (JSONStringRealm.captured (asPlain s)) s i
  length := JSONReviver.arrayLength
  keys := JSONReviver.objectKeys
  number := NumberText.render

def ops (start : State) : JSONSetup.Ops Info where
  writer := writer start
  boxedKey := JSONMethodConvert.key
  boxedSpace := JSONMethodConvert.primitive

theorem getter_read {start s i k out}
    (ok : (writer start).getV s (.object i) k = some out) :
    Get getter s i (.string k) (.object i) s.nodes.length out := by
  change read s (.object i) k = _ at ok
  rw [read] at ok
  cases known : JSONStringRealm.inherited k with
  | false => rw [known] at ok; exact get_iff.mpr ok
  | true =>
    rw [known] at ok
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
    obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
    exact get_iff.mpr done

theorem number_hint {start s i n}
    (box : JSONStringRealm.wrapped (asPlain s) i = some (.number n)) :
    (ops start).boxedKey s i =
      (JSONMethodConvert.text s i (.number n)).map (Outcome.map some) ∧
    (ops start).boxedSpace s i = JSONMethodConvert.number s i (.number n) :=
  JSONMethodConvert.number_key box

theorem setup_throws {s i n err t filter u r x proto fuel}
    (choice : JSONSetup.Choose (ops s) s r (.normal filter,u))
    (box : JSONStringRealm.wrapped (asPlain u) i = some (.number n))
    (abrupt : JSONMethodConvert.convert u i (.number n) .number = some (.throwValue err,t)) :
    JSONSetup.Run (ops s) fuel proto s x r (.object i) (.throwValue err,t) := by
  apply JSONSetup.width_abrupt choice
  rw [JSONSetup.Width]
  exact Reviver.Through.throw (((number_hint (start := s) box).2).trans
    (JSONMethodConvert.number_abrupt abrupt))

end JsProof.Test262.JSONMethodHooks
