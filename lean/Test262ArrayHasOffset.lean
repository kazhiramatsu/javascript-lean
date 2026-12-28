import Test262ArrayHasTrap

/-!
The offset is converted by the actual ToPrimitive and ToNumber
operations. The user valueOf body writes array length with a Number
zero. Shared strict and non-strict assignment is justified by the
successful boolean result of the internal Set.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

def sizeOps : Arrays.SetLength.Methods Events := ArraySize.methods ArrayPrepare.rangeProto

def clear (h : Memory) : Option Memory := do
  let (.normal true,t) ← Arrays.SetLength.set sizeOps source (num 0) h | none
  return t

def conversions (p : Program) : Conversion.Operations Events where
  get h i k := get ArraySize.inert h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object offsetFn)
  call h fn self args :=
    if fn = .object offsetFn ∧ self = .object offsetId ∧ args = [] then
      (clear h).map fun t => (.normal (.primitive (.number p.offset)),t)
    else none

def numbers (p : Program) : Objects.Strings.Ops Events :=
  {sizeOps.numbers with conversion := conversions p}

def convert (p : Program) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber (numbers p) h v).map (Outcome.map ArraySearch.truncate)

/-- The helper forbids all inherited Gets and this profile checks
only a length Get. No indexed Get can discharge this obligation. -/
def readLength (h : Memory) (i : ObjectId) (k : Key) : Option (Outcome Events V) := do
  guard (decide (i = source ∧ k = lengthKey))
  let o ← h.node i
  let some (.data v _ _ _) := o.own k | none
  return (.normal v,h)

def ops (p : Program) : ArraySearch.Ops Events :=
  ⟨fun _ _ => none,readLength,has,convert p⟩

variable {p : Program} {h t : Memory} {i : ObjectId} {k : Key} {out : Outcome Events V}

theorem shrink (yes : clear h = some t) (strict : Bool) :
    Arrays.SetLength.Invoked sizeOps source (.assign strict (num 0)) h (.normal (num 0),t) := by
  obtain ⟨⟨status,_⟩,wrote,done⟩ := unpack yes
  cases status with
  | normal b =>
    cases b <;> cases done
    exact ⟨_,Arrays.SetLength.set_iff.mp wrote,by cases strict <;> rfl⟩
  | _ => cases done

theorem own_read (yes : readLength h i k = some out) :
    i = source ∧ k = lengthKey ∧
      Get ArraySize.inert h i k (.object i) h.nodes.length out := by
  obtain ⟨_,valid,rest⟩ := unpack yes
  obtain ⟨a,b⟩ := of_decide_eq_true (guarded valid)
  obtain ⟨o,node,done⟩ := unpack rest
  cases own : o.own k with
  | none => rw [own] at done;cases done
  | some d =>
    rw [own] at done
    cases d with
    | accessor => cases done
    | data =>
      cases done
      have found := (Search.own (n:=0) node own).mono
        (Nat.lt_of_le_of_lt (Nat.zero_le i) (Heap.node_lt node))
      exact ⟨a,b,_,found,.data⟩

set_option exponentiation.threshold 4096 in
theorem conversion (prepared : p.setup = some h) (cleared : clear h = some t) :
    convert p h (.object offsetId) = some (.normal (ArraySearch.truncate p.offset),t) := by
  rw [(attached p).2.2.2] at prepared
  cases prepared
  let live := ((Prototypes.replace p.initial source (literal p.input)
    (some proxyId) |>.allocate offsetObject).2.allocate ArrayHost.freshFn).2
  let methods := conversions p
  have absent : methods.get live offsetId (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal .undef,live) := rfl
  have valueOf : methods.get live offsetId Conversion.valueOfKey =
      some (.normal (.object offsetFn),live) := rfl
  have ran : methods.call live (.object offsetFn) (.object offsetId) [] =
      some (.normal (.primitive (.number p.offset)),t) := by
    change (clear live).map _ = _
    change clear live = _ at cleared
    rw [cleared];rfl
  have invoked := Conversion.Attempts.called valueOf rfl ran
  have primitive : Conversion.Exotic.Converts methods Symbols.Constant.toPrimitive.id live
      (some .number) (.object offsetId) (.normal (.primitive (.number p.offset)),t) :=
    Conversion.Exotic.FromObject.fallback absent rfl (.immediate invoked)
  have number : Objects.Strings.toNumber (numbers p) live (.object offsetId) =
      some (.normal p.offset,t) := Objects.Strings.coerce_iff.mpr (.value primitive rfl)
  change convert p live _ = _
  rw [convert,number];rfl
end JsProof.Test262.ArrayHas
