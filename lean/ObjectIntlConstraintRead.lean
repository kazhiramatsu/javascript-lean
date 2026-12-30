import ObjectIntlConstraint
import ObjectIntlLanguageEntry
import ObjectIntlOptionGate

/-!
A proof of rejection through the actual option read. All earlier
Get operations see the prescribed absent values. The final operation
uses the appropriate primitive conversion on the same heap. Only
a successful conversion with an inadmissible result allocates RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Constraint
open Values (Text Number Datum)
open Options (Site ReadTo select literal_data)
variable {S : Type}

def Rule.numbers : Rule → Option (Nat × Nat)
  | .between lo hi => some (lo,hi)
  | _ => none

def invalid (codec : Strings.Codec) (rule : Rule) (v : Value) : Bool :=
  if v = .undef then false else
  match rule.numbers with
  | some (lo,hi) =>
    match codec.asNumber v with
    | some (.normal n) => !within lo hi n
    | _ => false
  | none =>
    match codec.asText v with
    | some (.normal t) => rule.reject t
    | _ => false

def finish (ops : Strings.Ops S) (rule : Rule) (proto : ObjectId) (v : Value) (h : Heap S)
    : Option (Outcome S Value) := do
  guard (v ≠ .undef)
  match rule.numbers with
  | some (lo,hi) =>
    let got ← Strings.toNumber ops h v
    got.bind fun n t => if within lo hi n then none else some (LocaleEntry.range proto t)
  | none =>
    let got ← Strings.toText ops h v
    got.bind fun x t => if rule.reject x then some (LocaleEntry.range proto t) else none

inductive Invalid (ops : Strings.Ops S) (h : Heap S) (rule : Rule) (v : Value) : Prop where
  | number : v ≠ .undef → rule.numbers = some (lo,hi) →
      Strings.Coerced ops h v .number ops.codec.asNumber (.normal n,h) →
      ¬ Bounded lo hi n → Invalid ops h rule v
  | text : v ≠ .undef → rule.numbers = none →
      Strings.Coerced ops h v .string ops.codec.asText (.normal t,h) →
      rule.reject t = true → ¬ rule.Valid t → Invalid ops h rule v

variable {ops : Strings.Ops S} {h : Heap S} {rule : Rule} {v : Value}

theorem consequence (ok : invalid ops.codec rule v = true) :
    Invalid ops h rule v := by
  rw [invalid] at ok
  split at ok
  · contradiction
  next ne =>
    split at ok
    next lo hi has =>
      split at ok
      next n converted =>
        refine .number (n:=n) ne has ?_ ?_
        · cases v with
          | primitive d => exact .value (x:=.primitive d) rfl converted
          | symbol | object => cases converted
        · intro yes;rw [within_iff.mpr yes] at ok;contradiction
      next => contradiction
    next absent =>
      split at ok
      next t rendered =>
        refine .text ne absent ?_ ok (rejected ok)
        cases v with
        | primitive d => exact .value (x:=.primitive d) rfl rendered
        | symbol | object => cases rendered
      next => contradiction

theorem Invalid.ran (bad : Invalid ops h rule v) (proto : ObjectId) :
    finish ops rule proto v h = some (LocaleEntry.range proto h) := by
  cases bad with
  | @number lo hi n ne eq got no =>
    have deny : within lo hi n = false := Bool.eq_false_iff.mpr fun yes => no (within_iff.mp yes)
    have num : Strings.toNumber ops h v = some (.normal n,h) := Strings.coerce_iff.mpr got
    rw [finish,guard,ite_eq_left ne]
    dsimp only [Bind.bind,Option.bind]
    rw [eq]
    dsimp only
    rw [num]
    dsimp only [Outcome.bind]
    rw [deny];rfl
  | @text t ne eq got yes _ =>
    have txt : Strings.toText ops h v = some (.normal t,h) := Strings.coerce_iff.mpr got
    rw [finish,guard,ite_eq_left ne]
    dsimp only [Bind.bind,Option.bind]
    rw [eq]
    dsimp only
    rw [txt]
    dsimp only [Outcome.bind]
    rw [yes];rfl

structure Denied (ops : Strings.Ops S) (call : Calls S)
    (c : Column) (h : Heap S) (i : ObjectId) (v : Value) : Prop where
  prepare : ∀ box, (Site.mk c.service false).prepare box h (.object i) = some ⟨.normal i,h,[]⟩
  prior : ReadTo c.service call h i c.key v c.schedule
  outside : Invalid ops h c.rule v
  range : ∀ proto, select c.service call i c.key (finish ops c.rule proto) c.schedule h =
      some (LocaleEntry.range proto h)

theorem denied_at {c : Column} (ok : invalid ops.codec c.rule v = true)
    (call : Calls S) (plain : h.node 0 = some {}) {i}
    (node : h.node i = some (c.option.literalBag v)) :
    Denied ops call c h i v := by
  have read := (literal_data c.option v).read node plain (reached c) call
  have bad : Invalid ops h c.rule v := consequence ok
  exact ⟨fun box => Site.object ..,read,bad,fun proto => (read.select_eq _).trans (bad.ran proto)⟩

theorem denied {c : Column} (ok : invalid ops.codec c.rule v = true)
    (call : Calls S) (plain : h.node 0 = some {}) :
    let pair := h.allocate (c.option.literalBag v)
    Denied ops call c pair.2 pair.1 v :=
  denied_at ok call (Heap.allocate_preserves plain _) (h.node_allocate _)

end JsProof.Objects.Intl.Constraint
