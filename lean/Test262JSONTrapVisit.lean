import Test262JSONTrapHooks

/-! Split proxy classification, length access, integer conversion,
and own enumeration. Reject unsupported conversions instead of
reporting a type error. A revoked proxy fails during IsArray. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONTrap
open Objects
open Values (Text)
open GeneratorMeta (V Store)

variable {S : Type}

def enumerate (ops : Proxies.Hooks S) (i : ObjectId) :
    List Key → Heap S → Option (Outcome S (List Text))
  | [],h => some (.normal [],h)
  | .symbol _ :: tail,h => enumerate ops i tail h
  | .string name :: tail,h =>
    Reviver.thenDo (Proxies.own ops h i (.string name)) fun d t =>
      Reviver.thenDo (enumerate ops i tail t) fun rest u =>
        if d.any Descriptor.enumerable then some (.normal (name :: rest),u)
        else some (.normal rest,u)

def names (ops : Proxies.Hooks S) (h : Heap S) (i : ObjectId) :=
  Reviver.thenDo (Proxies.keys ops h i) (enumerate ops i)

theorem names_thrown {ops : Proxies.Hooks S} {h i ex t}
    (stop : Proxies.keys ops h i = some (.throwValue ex,t)) :
    names ops h i = some (.throwValue ex,t) := by
  rw [names,stop]
  rfl

def get (ops : Proxies.Hooks S) (s : Heap S) (i : ObjectId) (k : Key) :=
  Proxies.Chain.read ops JSONReviver.noGetters k (.object i) 4 s i

def brand (trap : Trap) (source : Store) (s : State) (i : ObjectId) :
    Option (Outcome Log Bool) := do
  let out ← Proxies.Chain.isArray (hooks trap) (JSONReviver.arrayTag source) s 4 i
  match out with
  | (.typeError,t) =>
    guard (link trap s i = .revoked)
    return (.typeError,{t with extra := {t.extra with failed := some .revoked}})
  | _ => return out

theorem revoked_marked (source : Store) (s : State) :
    brand .revoked source s proxyId =
      some (.typeError,{s with extra := {s.extra with failed := some .revoked}}) := rfl

def exactLength {T : Type} (v : V) (s : Heap T) : Option (Outcome T Nat) := do
  let .primitive (.number x) := v | none
  let n ← Arrays.asLength x
  guard (n ≤ 4096)
  return (.normal n,s)

def coerce (v : V) (s : State) : Option (Outcome Log Nat) :=
  if v = .object coercerId then
    Reviver.thenDo (Conversion.ordinary conversion s coercerId .number) exactLength
  else exactLength v s

def length (trap : Trap) (s : State) (i : ObjectId) :=
  Reviver.thenDo (get (hooks trap) s i Assign.lengthKey) coerce

theorem length_stops {trap s i ex t}
    (stop : get (hooks trap) s i Assign.lengthKey = some (.throwValue ex,t)) :
    length trap s i = some (.throwValue ex,t) := by
  rw [length,stop]
  rfl

theorem coerced {trap s i t}
    (obtained : get (hooks trap) s i Assign.lengthKey = some (.normal (.object coercerId),t))
    (node : t.node coercerId = some coercer) (space : t.nodes.length = n+1) :
    length trap s i = some (fault .valueOf t) := by
  rw [length,obtained]
  change coerce (.object coercerId) t = _
  rw [coerce,ite_eq_left rfl,Conversion.ordinary_iff.mpr (conversion_throws node space)]
  rfl

def create (trap : Trap) (source : Store) (s : State) (i : ObjectId) (k : Text) (v : V) :=
  Proxies.dispatch (hooks trap) .define
    (fun h j => JSONReviver.data source h j k v)
    (fun h f owner target => Integrity.Proxy.finishDefine target (.string k) (.full (.fresh v))
      ((edits trap).define h f owner target (.string k) (.full (.fresh v)))) s i

theorem create_thrown {s : State}
    (chosen : select s handlerId (method .define) = (.normal (some trapFn),s))
    (source : Store) (k : Text) (v : V) :
    create .define source s proxyId k v =
      Integrity.Proxy.define (edits .define) s proxyId (.string k) (.full (.fresh v)) := by
  rw [define_throw chosen]
  unfold create
  rw [Proxies.trapped_after_lookup (t:=targetId) (handler:=handlerId) (f:=trapFn) rfl rfl chosen]
  rfl

end JsProof.Test262.JSONTrap
