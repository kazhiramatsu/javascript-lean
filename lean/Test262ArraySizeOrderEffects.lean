import Test262ArraySizeOrderWorld

/-!
Model the actual bodies of the two conversion functions. An
exotic hint is pushed before the array is locked. The ordinary path
increments its captured Number before the strict comparison and
reads the final length from the resulting state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def lock (h : Memory) : Option Memory := do
  let (.normal (.object i),t) ← SetLength.invoke (ArraySize.methods rangeProto) h.extra.receiver
    (.define .object (.object lockDesc)) h | none
  guard (decide (i = h.extra.receiver))
  return t

def push (h : Memory) (v : V) : Option Memory := do
  guard (decide (Indexed.read h h.extra.log (key "push") = some (.object pushFn)))
  Iteration.Append.push h h.extra.log [v]

def bumped (h : Memory) (n : Number) := {h with extra:={h.extra with count:=n}}

def afterCount (h : Memory) (n test : Number) :=
  if n.strictEqual test then some (bumped h n) else lock (bumped h n)

def body : Method → Memory → List V → Option (Number × Memory)
  | .exotic result,h,[hint] => do return (result,← lock (← push h hint))
  | .ordinary delta test,h,[] => do
    let count ← Compound.ArithmeticNumber.sum h.extra.count delta
    let z ← afterCount h count test
    let .primitive (.number n) ← Indexed.read z z.extra.receiver lengthKey | none
    return (n,z)
  | _,_,_ => none

def inputs : Method → List V
  | .exotic _ => [Conversion.Exotic.argument (some .number)]
  | .ordinary .. => []

def call (m : Method) (h : Memory) (fn self : V) (args : List V) :
    Option (Outcome State V) := do
  guard (decide (fn = .object callback ∧ self = .object source))
  let (n,t) ← body m h args
  return (.normal (.primitive (.number n)),t)

def conversion (m : Method) : Conversion.Operations State where
  get h i k := Objects.get ArraySize.inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object callback)
  call := call m

def numbers (m : Method) : Objects.Strings.Ops State :=
  {(ArraySize.methods rangeProto).numbers with conversion:=conversion m}

def methods (m : Method) : SetLength.Methods State :=
  {ArraySize.methods rangeProto with numbers:=numbers m}

variable {m : Method} {h t z : Memory} {v : V} {n test delta : Number}

theorem locked (ok : lock h = some t) :
    Invoked (ArraySize.methods rangeProto) h.extra.receiver (.define .object (.object lockDesc)) h
      (.normal (.object h.extra.receiver),t) := by
  obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
  cases c with
  | normal x =>
    cases x with
    | object i =>
      obtain ⟨_,g,eq⟩ := unpack ok
      cases eq
      cases of_decide_eq_true (guarded g)
      exact SetLength.invoked_iff.mp ran
    | _ => cases ok
  | _ => cases ok

theorem pushed (ok : push h v = some t) :
    (∀ call, Get call h h.extra.log (key "push") (.object h.extra.log) h.nodes.length
      (.normal (.object pushFn),h)) ∧
    ∃ n, Iteration.Append.Executes h (ArrayEnds.insert h.extra.log n n [v]).script t := by
  obtain ⟨_,read,done⟩ := unpack ok
  obtain ⟨_,n,_,_,_,exec⟩ := Iteration.Append.plan done
  exact ⟨Indexed.get_data (of_decide_eq_true (guarded read)),n,exec⟩

theorem counted (ok : body (.ordinary delta test) h [] = some (n,t)) :
    ∃ next, Compound.ArithmeticNumber.sum h.extra.count delta = some next ∧
      afterCount h next test = some t ∧
      ∀ call, Get call t t.extra.receiver lengthKey (.object t.extra.receiver) t.nodes.length
        (.normal (.primitive (.number n)),t) := by
  obtain ⟨next,inc,ok⟩ := unpack ok
  obtain ⟨state,changed,ok⟩ := unpack ok
  obtain ⟨x,read,done⟩ := unpack ok
  cases x with
  | primitive x =>
    cases x <;> cases done
    exact ⟨next,inc,changed,Indexed.get_data read⟩
  | _ => cases done
end JsProof.Test262.ArraySizeOrder
