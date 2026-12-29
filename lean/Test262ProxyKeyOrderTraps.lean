import Test262PreventAbrupt
import ObjectDefineProperties

/-! A single proxy trap may log a property key and either forward the
descriptor operation to its ordinary target or return undefined. The
handler has no ownKeys method. Query order comes from the target,
never from the expected compareArray operand. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open IntegrityHandler (target handler proxy trap receives)

abbrev Event := Key × Option Objects.Properties.Fields
abbrev State := List Event
abbrev World := Heap State

inductive Trap where
  | read | hide | define
  deriving Repr, Lean.ToExpr, DecidableEq

def Trap.method : Trap → Proxies.Method
  | .read | .hide => .own
  | .define => .define

def record (h : World) (k : Key) (fields : Option Objects.Properties.Fields) : World :=
  {h with extra := h.extra ++ [(k,fields)]}

def getOwn (m : Trap) (h : World) (fn receiver arg : ObjectId) (k : Key) :
    Outcome State Proxies.Report :=
  if !receives fn receiver arg then (.typeError,h) else
  let t := record h k none
  match m with
  | .hide => (.normal .missing,t)
  | .read =>
    match Integrity.ordinary.own t arg k with
    | some (.normal (some d),u) => (.normal (.full d),u)
    | some (.normal none,u) => (.normal .missing,u)
    | _ => (.typeError,t)
  | .define => (.typeError,h)

def forward (h : World) (fn receiver arg : ObjectId) (k : Key)
    (fields : Objects.Properties.Fields) : Outcome State Bool :=
  if !receives fn receiver arg then (.typeError,h) else
  let t := record h k (some fields)
  (Integrity.ordinary.define t arg k fields).getD (.typeError,t)

def hooks (m : Trap) : Integrity.Proxy.Hooks State where
  base := {IntegrityHandler.base with own := getOwn m}
  define := forward
  prevent h _ _ _ := (.typeError,h)
  extensible h _ _ _ := (.typeError,h)

def ops (m : Trap) := Integrity.Proxy.ops (hooks m)

theorem hidden (h : World) (k : Key) :
    getOwn .hide h trap handler target k = (.normal .missing,record h k none) := rfl

theorem forwarded {h : World} {k : Key} {fields} {out}
    (defined : Integrity.ordinary.define (record h k (some fields)) target k fields = some out) :
    forward h trap handler target k fields = out := by
  change (Integrity.ordinary.define (record h k (some fields)) target k fields).getD _ = _
  rw [defined];rfl

theorem reported {h : World} {k : Key} {o : Object} {d : Descriptor}
    (node : h.node target = some o) (hit : o.own k = some d) :
    getOwn .read h trap handler target k = (.normal (.full d),record h k none) := by
  have own : Integrity.ordinary.own (record h k none) target k =
      some (.normal (some d),record h k none) := by
    dsimp only [Integrity.ordinary]
    rw [show (record h k none).node target = some o from node]
    change some (Objects.Completion.normal (o.own k),record h k none) = _
    rw [hit]
  rw [getOwn,ite_eq_right (by decide)]
  dsimp only
  rw [own]

theorem untrapped {h : World} {m : Trap} {o : Object}
    (node : h.node target = some o)
    (gone : (hooks m).base.lookup h handler .keys = (.normal none,h)) :
    (ops m).keys h proxy = some (.normal o.ownKeys,h) := by
  change Proxies.keys (hooks m).base h proxy = _
  rw [Proxies.keys,Proxies.forwarded (t := target) (i := proxy) rfl rfl gone,node]
  rfl

end JsProof.Test262.ProxyKeyOrder
