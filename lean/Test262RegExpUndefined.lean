import Test262RegExpSourceRealm

/-! Forms of a missing or undefined second argument. A later var is
instantiated as a fresh own global data property before execution.
An immediately invoked anonymous empty body has no observable writes
and falls through to undefined. Its inaccessible closure and activation
records are outside the projected heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUndefined
open Objects
open RegExpIterator (globalId)
open StringScripts (World)
open PrimitiveHome (key)

inductive Form where
  | omitted | global | voidZero | empty | hoisted (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def define (h : World) (name : String) (mutable : Bool) : World :=
  let root := (h.node globalId).getD {}
  h.setNode globalId (root.put (key name) (.data .undef mutable mutable false))

def initial (arg : Form) : StringFlags.Realm :=
  let h := define RegExpSource.initial.heap "undefined" false
  let u := match arg with
    | .hoisted name => define h name true
    | _ => h
  ⟨u,{}⟩

theorem defined {h : World} (found : h.node globalId = some root) (name : String) (changeable : Bool) :
    (define h name changeable).node globalId =
      some (root.put (key name) (.data .undef changeable changeable false)) := by
  rw [define,found]
  exact Heap.node_setNode found _

def available (h : World) (name : String) (changeable : Bool) :=
  decide (search h globalId (key name) 1 =
    some (some ⟨globalId,.data .undef changeable changeable false⟩))

def check (h : World) : Form → Bool
  | .global => available h "undefined" false
  | .hoisted name => available h name true
  | _ => true

def emptyBody : StringScripts.Body := ⟨none,.give (.atom (.datum .undef))⟩

inductive Evaluated (h : World) : Form → Objects.Value → Prop where
  | omitted : Evaluated h .omitted .undef
  | voidZero : Evaluated h .voidZero .undef
  | global : Get StringScripts.getter h globalId (key "undefined") (.object globalId) 1
      (.normal .undef,h) → Evaluated h .global .undef
  | empty : StringScripts.invoke emptyBody h = some (.normal .undef,h) →
      Evaluated h .empty .undef
  | declared : Get StringScripts.getter h globalId (key name) (.object globalId) 1
      (.normal .undef,h) → Evaluated h (.hoisted name) .undef

theorem value (ok : available h name changeable = true) :
    Get StringScripts.getter h globalId (key name) (.object globalId) 1 (.normal .undef,h) :=
  ⟨_,search_iff.mpr (of_decide_eq_true ok),read_iff.mpr rfl⟩

theorem evaluated (ok : check h arg = true) : Evaluated h arg .undef := by
  cases arg with
  | omitted => exact .omitted
  | voidZero => exact .voidZero
  | global => exact .global (value ok)
  | hoisted => exact .declared (value ok)
  | empty => exact .empty rfl

end JsProof.Test262.RegExpUndefined
