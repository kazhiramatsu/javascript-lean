import Test262ArrayPrepareRealm
import Test262NumericText

/-!
Receiver lengths may be a number or an object with two own methods.
The first method creates an object, so OrdinaryToPrimitive must try
the second in the resulting heap. No retries and no rollback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
def Size.raw : Size → V
  | .direct n => num n
  | .boxed .. => .object control

def Receiver.literal (o : Receiver) : Object :=
  let first := plain.put (indexKey o.first) (.fresh (num o.item))
  let items := match o.second with
    | some y => first.put (indexKey (o.first+1)) (.fresh (num y))
    | none => first
  items.put lengthKey (.fresh o.size.raw)

def controlObject :=
  (plain.put Conversion.valueOfKey (.fresh (.object expected))).put
    Conversion.toStringKey (.fresh (.object repeated))

def slotKey : Body → Key
  | .mark .. => key "accessed"
  | _ => key "testResult"

def Call.firstKey (p : Call) := key (Read.names p.method.folds).1
def Call.secondKey (p : Call) := key (Read.names p.method.folds).2

def Call.bindings (p : Call) : Object :=
  let locals := variableSlot (variableSlot plain (key "obj") (.object source))
    (key "callbackfn") (.object mapFn)
  let vars := match p.start with
    | none => locals
    | some b => variableSlot locals (slotKey p.body) (flag b)
  match p.receiver.size with
  | .direct _ => vars
  | .boxed .. =>
    variableSlot (variableSlot vars p.firstKey (flag false)) p.secondKey (flag false)

def Call.initial (p : Call) :=
  installed p.method p.receiver.literal controlObject p.bindings

abbrev Reply := Outcome State V

def returning (h : Memory) : Option Text → Reply
  | none =>
    let (i,t) := h.allocate plain
    (.normal (.object i),t)
  | some s => (.normal (.primitive (.text s)),h)

def conversionBody (p : Call) (h : Memory) (fn : V) : Option Reply := do
  let .boxed a b ans := p.receiver.size | none
  if fn = .object expected then
    return returning (← IteratorMutate.setValue h global p.firstKey (flag a)) none
  guard (decide (fn = .object repeated))
  return returning (← IteratorMutate.setValue h global p.secondKey (flag b)) ans

def conversions (p : Call) : Conversion.Operations State where
  get h i k := Objects.get IteratorCells.invoke h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object expected ∨ v = .object repeated)
  call h fn self args := if self = .object control ∧ args = [] then conversionBody p h fn else none

def numbers (p : Call) : Objects.Strings.Ops State where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := conversions p
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def convert (p : Call) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber (numbers p) h v).map (Outcome.map ArraySearch.truncate)

theorem convert_iff {p h v r} : convert p h v = some r ↔
    ∃ z, Objects.Strings.Coerced (numbers p) h v .number (numbers p).codec.asNumber z ∧
      z.map ArraySearch.truncate = r := by
  constructor
  · intro ok
    obtain ⟨z,hit,eq⟩ := Assign.map_some ok
    exact ⟨z,Objects.Strings.coerce_iff.mp hit,eq⟩
  · rintro ⟨z,hit,rfl⟩
    have ok : Objects.Strings.toNumber (numbers p) h v = some z := Objects.Strings.coerce_iff.mpr hit
    rw [convert,ok]; rfl

theorem length_own (p : Call) :
    p.receiver.literal.own lengthKey = some (.fresh p.receiver.size.raw) := by
  unfold Receiver.literal
  apply Object.own_put

theorem own_length (p : Call) :
    Get IteratorCells.invoke p.initial source lengthKey (.object source) p.initial.nodes.length
      (.normal p.receiver.size.raw,p.initial) :=
  ⟨_,Search.own (o:=p.receiver.literal) (n:=24) rfl (length_own p),.data⟩

theorem method_receiver {p h fn self args out}
    (ok : (conversions p).call h fn self args = some out) :
    self = .object control ∧ args = [] := by
  change (if self = .object control ∧ args = [] then conversionBody p h fn else none) = _ at ok
  split at ok
  · assumption
  · cases ok
end JsProof.Test262.ArrayPrepare
