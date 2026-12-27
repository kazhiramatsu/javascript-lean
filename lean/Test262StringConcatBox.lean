import ObjectStringConcatThrow
import Test262StringConcat

/-! Construct a String wrapper and discard the primitive concat result.
For arbitrary primitive arguments the complete caller heap is retained.
The following loose comparison obtains the original [[StringData]] by
ToPrimitive with the default hint, then compares two text primitives. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringConcatEffect
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringConcat (site method initial)
open StringSplitOrder (ops)
open StringCalls (Input)
open StringCalls.Parser (datum)

structure Box where
  name : String
  value : Text
  args : List Datum
  expected : Text
  deriving Lean.ToExpr

def receiver := Objects.Value.object initial.nodes.length

def Box.allocated (b : Box) : World :=
  let (i,t) := initial.allocate (StringScripts.proto 13)
  {t with extra.wrappers := [(i,.primitive (.text b.value))]}

def Box.heap (b : Box) : World := StringCalls.remember b.name receiver b.allocated

def Box.call (b : Box) : StringCoercion.Call :=
  ⟨.plain (.name b.name),b.args.map (fun d => .plain (datum d))⟩

theorem held (b : Box) :
    b.heap.extra.read b.name = some receiver ∧
    StringCalls.contents b.heap receiver = some b.value :=
  ⟨StringCast.read_back ⟨b.allocated,[]⟩ b.name receiver,rfl⟩

theorem constructed (b : Box) (safe : Strings.allowed b.value = true) :
    ∃ t, (Input.string true (datum (.text b.value))).eval initial = some (receiver,t) ∧
      b.heap = StringCalls.remember b.name receiver t := by
  refine ⟨b.allocated,?_,rfl⟩
  have identity : Strings.toText StringCalls.ops initial (.primitive (.text b.value)) =
      some (.normal b.value,initial) := by
    change (if Strings.allowed b.value then some (Objects.Completion.normal b.value)
      else none).map (fun c => (c,initial)) = _
    rw [ite_eq_left safe];rfl
  change (Strings.toText StringCalls.ops initial (.primitive (.text b.value))).bind _ = _
  rw [identity];rfl

theorem literals (xs : List Datum) (h : World) :
    StringCalls.args (xs.map (fun d => .plain (datum d))) h = some (xs.map Objects.Value.primitive,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,StringCalls.args]
    change (StringCalls.args _ h).bind _ = _
    rw [ih];rfl

theorem member (b : Box) :
    StringCoercion.resolve site b.heap b.call =
      some (receiver,b.args.map Objects.Value.primitive,b.heap) := by
  have base : b.call.base.eval b.heap = some (receiver,b.heap) := by
    change (b.heap.extra.read b.name).bind _ = _
    rw [(held b).1];rfl
  have lookup : site.lookup b.heap receiver = some (.normal site.value,b.heap) := rfl
  rw [StringCoercion.resolve,base]
  dsimp only [Bind.bind,Option.bind]
  rw [lookup]
  dsimp only
  rw [ite_eq_left rfl]
  have all : StringCalls.args b.call.args b.heap =
      some (b.args.map Objects.Value.primitive,b.heap) := literals b.args b.heap
  rw [all];rfl

theorem asText (b : Box) (safe : Strings.allowed b.value = true) :
    Strings.toText (ops []) b.heap receiver = some (.normal b.value,b.heap) := by
  change (if Strings.allowed b.value then some (Objects.Completion.normal b.value)
    else none).map (fun c => (c,b.heap)) = _
  rw [ite_eq_left safe];rfl

theorem unchanged {b : Box} (safe : Strings.allowed b.value = true)
    (ok : StringConcat.evaluate ⟨b.heap,[]⟩ b.call = some (d,t)) : t = b.heap := by
  rw [StringConcat.evaluate,member] at ok
  change (method.run StringBuild.capacity (ops []) b.heap receiver
    (b.args.map Objects.Value.primitive)).bind _ = _ at ok
  obtain ⟨⟨result,u,events⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | value s =>
    cases done
    obtain ⟨_,x,mid,tail,first,more,_⟩ := Strings.Build.receiver_iff.mp ran
    have same := (asText b safe).symm.trans first
    cases same
    exact (Strings.Build.concat_iff.mp more).unchanged
  | _ => cases done

theorem defaultHint (b : Box) :
    Conversion.Exotic.Converts (ops []).conversion (ops []).toPrimitive
      b.heap none receiver (.normal (.primitive (.text b.value)),b.heap) :=
  Conversion.Exotic.run_iff.mp rfl

def Box.run (b : Box) : Option World := do
  if Strings.allowed b.value then
    let (_,t) ← StringConcat.evaluate ⟨b.heap,[]⟩ b.call
    let x ← t.extra.read b.name
    let (.normal (.primitive (.text str)),u) ← Conversion.Exotic.run
      (ops []).conversion (ops []).toPrimitive t none x | none
    if Harness.strict (.text str) (.text b.expected) then return u else none
  else none

def Kept (b : Box) (z : World) :=
  (∃ t, (Input.string true (datum (.text b.value))).eval initial = some (receiver,t) ∧
    b.heap = StringCalls.remember b.name receiver t) ∧
  (∃ result, StringConcat.Answer ⟨b.heap,[]⟩ b.call result b.heap) ∧
  b.heap.extra.read b.name = some receiver ∧
  StringCalls.contents b.heap receiver = some b.value ∧
  Conversion.Exotic.Converts (ops []).conversion (ops []).toPrimitive b.heap none receiver
    (.normal (.primitive (.text b.value)),z) ∧
  z = b.heap ∧ (!Harness.strict (.text b.value) (.text b.expected)) = false

theorem kept {b : Box} (ok : b.run = some z) : Kept b z := by
  rw [Box.run] at ok
  split at ok
  next valid =>
    obtain ⟨⟨d,t⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
    have eq := unchanged valid call
    subst t
    dsimp only at rest
    rw [(held b).1] at rest
    dsimp only [Bind.bind,Option.bind] at rest
    rw [Conversion.Exotic.run_iff.mpr (defaultHint b)] at rest
    dsimp only at rest
    split at rest
    next yes =>
      cases rest
      exact ⟨constructed b valid,⟨d,StringConcat.correct call⟩,(held b).1,(held b).2,
        defaultHint b,rfl,by rw [yes];rfl⟩
    next => cases rest
  next => cases ok

end JsProof.Test262.StringConcatEffect
