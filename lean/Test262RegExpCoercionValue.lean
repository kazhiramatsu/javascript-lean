import Test262StringSplitObject
import Test262RegExpUndefined

/-! Argument expressions have no free local references apart from
one explicit hoisted variable. Object creation keeps the conversion
closures and ordinary descriptors. Missing property reads exclude the
intrinsic and Annex B names and also check the heap at the actual read.
Object(string) creates a fresh wrapper with retained string data. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCoercion
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open StringSplitOrder (Methods Entries)

inductive Argument where
  | absent (form : RegExpUndefined.Form)
  | closed (x : StringSplitOrder.Source)
  | suppressed (fs : Entries)
  | missing (name : String)
  | boxed (s : Text)
  | immediate (d : Datum)
  deriving Lean.ToExpr, Repr

def objectName : Lookup := ⟨globalId,key "Object",.object RegExpSource.objectCtor⟩
def mute := proto 0 [(Conversion.toStringKey,.fresh .undef)]
def box (s : Text) := StringScripts.simple (.boxed (.datum (.text s)))
def closure (d : Datum) : StringScripts.Body := ⟨none,.give (.atom (.datum d))⟩

def load (h : World) (ms : Methods) : Argument → Option (Objects.Value × World × Methods)
  | .absent x => if RegExpUndefined.check h x then some (.undef,h,ms) else none
  | .closed x => StringSplitOrder.load h ms x
  | .suppressed fs => do
    let (i,t) := h.allocate mute
    return (.object i,← StringSplitOrder.fields i t ms fs)
  | .missing name =>
    let (i,t) := h.allocate (proto 0)
    if Realm.scriptIdentifier name && decide (search t i (key name) 3 = some none)
    then some (.undef,t,ms) else none
  | .boxed s => do
    if objectName.check h then
      let (v,t) ← box s h
      return (v,t,ms)
    else none
  | .immediate d => some (.primitive d,h,ms)

inductive Loaded (h : World) (ms : Methods) : Argument → Objects.Value → World → Methods → Prop where
  | absent : RegExpUndefined.Evaluated h x .undef → Loaded h ms (.absent x) .undef h ms
  | closed : StringSplitOrder.Loaded h ms x v t next → Loaded h ms (.closed x) v t next
  | suppressed : h.allocate mute = (i,t) → h.node i = none →
      StringSplitOrder.Built i t ms fs u next → Loaded h ms (.suppressed fs) (.object i) u next
  | missing : Realm.scriptIdentifier name = true → h.allocate (proto 0) = (i,t) →
      h.node i = none → Search t i (key name) 3 none →
      Get StringScripts.getter t i (key name) (.object i) 3 (.normal .undef,t) →
      Loaded h ms (.missing name) .undef t ms
  | boxed : objectName.Read h → box s h = some (.object i,t) → h.node i = none →
      StringCalls.contents t (.object i) = some s →
      Loaded h ms (.boxed s) (.object i) t ms
  | immediate : StringScripts.invoke (closure d) h = some (.normal (.primitive d),h) →
      Loaded h ms (.immediate d) (.primitive d) h ms

theorem boxed_string (h : World) (s : Text) :
    let i := h.nodes.length
    let t := (h.allocate (proto 13)).2
    let u := {t with extra.wrappers := (i,.primitive (.text s)) :: t.extra.wrappers}
    box s h = some (.object i,u) ∧ StringCalls.contents u (.object i) = some s := by
  refine ⟨rfl,?_⟩
  dsimp only [StringCalls.contents,List.find?]
  rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
  rfl

theorem loaded (ok : load h ms x = some (v,t,next)) : Loaded h ms x v t next := by
  cases x with
  | absent =>
    rw [load] at ok
    split at ok
    next good => cases ok;exact .absent (RegExpUndefined.evaluated good)
    next => cases ok
  | closed => exact .closed (StringSplitOrder.loaded ok)
  | suppressed =>
    obtain ⟨⟨u,more⟩,built,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .suppressed rfl (h.allocate_fresh mute) (StringSplitOrder.built built)
  | missing =>
    rw [load] at ok
    dsimp only at ok
    split at ok
    next valid =>
      cases ok
      obtain ⟨safe,absent⟩ := Bool.and_eq_true_iff.mp valid
      have found := search_iff.mpr (of_decide_eq_true absent)
      exact .missing safe rfl (h.allocate_fresh (proto 0)) found ⟨_,found,read_iff.mpr rfl⟩
    next => cases ok
  | boxed s =>
    rw [load] at ok
    split at ok
    next found =>
      obtain ⟨value,data⟩ := boxed_string h s
      rw [value] at ok
      cases ok
      exact .boxed (Lookup.read found) value (h.allocate_fresh (proto 13)) data
    next => cases ok
  | immediate => cases ok;exact .immediate rfl

end JsProof.Test262.RegExpCoercion
