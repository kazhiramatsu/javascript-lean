import Test262NumberBoxedSlot
import ObjectArrayJoinDispatch
import ObjectArrayCreate
import Test262NumberText

/-!
Array conversion starts with Object.prototype.valueOf returning the receiver. Array.prototype.toString then reads and calls join. An ordinary indexed walk snapshots length and renders each number with the shared decimal codec. The separator is absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberBoxed
open JsProof.Values JsProof.Objects
open NumberHooks (V)

namespace Dense

def entries (ns : List Nat) : List V := ns.map fun n => .primitive (.number (.ofNat n))

def arrayProto : Object :=
  (NumberHooks.empty.put Conversion.toStringKey (.data (.object 4) true false true)).put
    ArrayJoin.joinKey (.data (.object 5) true false true)

def start : Memory :=
  ⟨[NumberHooks.root,NumberHooks.empty,NumberHooks.empty,arrayProto,
    NumberHooks.empty,NumberHooks.empty],()⟩

def make (ns : List Nat) := Arrays.construct (some 3) (entries ns)

def created (o : Object) := (start.allocate o).2

def target := Objects.Value.object 6

def primitive : Strings.Ops Unit where
  codec := {codec with number := NumberText.render}
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def join : ArrayJoin.Ops Unit where
  base := ArraySearch.ordinary inert (fun _ _ => none) fun h v =>
    (Strings.toNumber primitive h v).map (Outcome.map ArraySearch.truncate)
  text h v := Strings.toText primitive h v

def dispatch (fuel : Nat) : ArrayJoin.Dispatch Unit where
  base := join.base
  callable _ v := decide (v = .object 5)
  intrinsic := .object 2
  call h fn self args :=
    if fn = .object 5 ∧ args = [] then
      (ArrayJoin.invoke join h self .undef fuel).map
        (Outcome.map fun s => Objects.Value.primitive (.text s))
    else none

def convert (fuel : Nat) : Conversion.Operations Unit where
  get h i k := Objects.get inert h i k (.object i) h.nodes.length
  callable _ f := decide (f = .object 1 ∨ f = .object 4)
  call h f self args :=
    if self = target ∧ args = [] then
      if f = .object 1 then some (.normal self,h)
      else if f = .object 4 then ArrayJoin.stringify (dispatch fuel) h self
      else none
    else none

def options (fuel : Nat) : Strings.Ops Unit := {primitive with conversion:=convert fuel}

def Made (ns : List Nat) (o : Object) :=
  Arrays.Constructs (some 3) (entries ns) (some o) ∧
  start.node 6 = none ∧ (created o).node 6 = some o

theorem made_iff : make ns = some o ↔ Made ns o :=
  ⟨fun h => ⟨Arrays.construct_iff.mp h,rfl,start.node_allocate _⟩,
   fun h => h.1.run⟩

theorem joined {h : Memory} {out : Outcome Unit V}
    (ok : (dispatch fuel).call h (.object 5) target [] = some out) :
    ∃ text cost, ArrayJoin.Executes join h target .undef text cost ∧ cost ≤ fuel ∧
      out = text.map (fun s => Objects.Value.primitive (.text s)) := by
  change (ArrayJoin.invoke join h target .undef fuel).map
    (Outcome.map fun s => Objects.Value.primitive (.text s)) = some out at ok
  obtain ⟨text,hit,eq⟩ := Assign.map_some ok
  obtain ⟨cost,exec,bound⟩ := ArrayJoin.invoke_iff.mp hit
  exact ⟨text,cost,exec,bound,eq.symm⟩

theorem numbered {h : Memory}
    (ok : Strings.toNumber (options fuel) h target = some out) :
    Strings.Coerced (options fuel) h target .number codec.asNumber out :=
  Strings.coerce_iff.mp ok

end Dense

end JsProof.Test262.NumberBoxed
