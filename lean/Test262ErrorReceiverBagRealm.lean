import Test262ErrorFamilyAllocation
import ObjectPlainReceiver
import ObjectHasInstance
import ObjectLineage
import Test262ArrayHiddenIndexRead

/-! Obtain the Error from the intrinsic constructor and keep its real
prototype. Accessor calls track their original receivers. Hidden own
properties, including an optional host-defined property, do not invoke
a getter in the collection pass. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorReceiverBag
open Values Objects
open Objects.Properties (Field Collects)
open EnumerateOwnFlag (fresh)
open Assignments (ascii)

abbrev V := Objects.Value
abbrev Events := List (V × Bool)
abbrev Memory := Heap Events

def key (x : String) := Key.string (ascii x)
def initial : ErrorFamily.World := { helpers := .plain }
def origin (s : Text) := (initial.build 4 (.given s)).2

theorem created (s : Text) :
    initial.invoke "Error" true (.given s) = some (.object 17,origin s) ∧
    (origin s).heap.node 17 = some (ErrorFamily.errorObject 4 (.given s)) ∧
    (origin s).role 17 = .instanceData := by
  obtain ⟨i,v,_,node,role,_⟩ := ErrorFamily.built initial 4 (.given s)
  change Objects.Value.object 17 = Objects.Value.object i at v
  cases v
  exact ⟨rfl,node,role⟩

theorem hidden_start {S} {hooks : Objects.Properties.Hooks S} {fuel i}
    {h : Heap S} {o : Object} {keys later : List Key} {out}
    (node : h.node i = some o)
    (hidden : ∀ k ∈ keys, ∃ d, o.own k = some d ∧ d.enumerable = false)
    (rest : Collects hooks fuel i h later out) :
    Collects hooks fuel i h (keys ++ later) out := by
  induction keys with
  | nil => exact rest
  | cons k ks ih =>
    obtain ⟨d,own,off⟩ := hidden k (.head _)
    exact .skip (Objects.Properties.ignores_hidden node own off)
      (ih fun j mem => hidden j (.tail _ mem))

def instanceOps : HasInstance.Ops Events :=
  ⟨fun _ i => i == 3, fun _ _ => none, fun _ _ _ => none,
   fun h i => get ArraySize.inert h i (key "prototype") (.object i) 4,
   fun h i parent => do return (.normal (← Lineage.contains h i parent),h)⟩

def inspect (h : Memory) (v : V) := HasInstance.run instanceOps h (.object 3) v

def probe (h : Memory) (v : V) : Outcome Events V :=
  match inspect h v with
  | some (.normal b,t) =>
    let (i,z) := t.allocate fresh
    (.normal (.object i),{z with extra := (v,b)::t.extra})
  | _ => (.typeError,h)

def handler (fn : ObjectId) : Objects.Properties.Hooks Events :=
  ⟨fun i self args h => if i == fn && args.isEmpty then probe h self else (.typeError,h),
    fun _ i => i == fn⟩

def attributes (fn : ObjectId) :=
  (fresh.put Field.getter.key (.fresh (.object fn))).put Field.enumerable.key
    (.fresh (.primitive (.flag true)))

def number (n : Nat) : V := .primitive (.number (Number.ofNat n))
def values (n : Nat) := fresh.put Field.value.key (.fresh (number n))

end JsProof.Test262.ErrorReceiverBag
