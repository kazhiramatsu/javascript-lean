import Test262EnumerateTrapsLookup

/-!
Forwarding and active-call laws. The keys callback creates precisely the
array prescribed by the ordinary getOwnPropertyNames algorithm. Descriptor
and get callbacks record the actual key, preserving the selected receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
variable {h t : HeapState} {k : Key} {o : Object} {i : ObjectId}
  {v : V} {d : Descriptor} {active : Bool}

theorem string_projection (xs : List Key) :
    xs.filterMap Objects.Enumerate.onlyNames =
      (xs.filter fun k => match k with | .string _ => true | _ => false).map
        Objects.Enumerate.nameValue := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    cases first <;> rw [List.filterMap_cons,List.filter_cons,ih]
    · rfl
    · rfl

theorem ordinary_names (node : h.node base = some o)
    (array : Objects.Enumerate.create arrayFactory h
      ((stringKeys o).map Objects.Enumerate.nameValue) = some (i,t)) :
    Objects.Enumerate.run (Objects.Enumerate.ordinary arrayFactory noCall Assign.noBox)
      h .names (.object base) = some ⟨.normal i,t,
        [.effect (.keys base (.normal o.ownKeys)),
          .array ((stringKeys o).map Objects.Enumerate.nameValue) i]⟩ ∧
    returnNames h o = (.normal (stringKeys o),record t (.listed (stringKeys o))) := by
  have same : o.ownKeys.filterMap Objects.Enumerate.onlyNames =
      (stringKeys o).map Objects.Enumerate.nameValue := string_projection _
  constructor
  · rw [Objects.Enumerate.names node,Objects.Enumerate.observed,same,array]
    rfl
  · unfold returnNames
    dsimp only
    rw [array]

theorem direct (h : HeapState) (active : Bool) :
    (hooks active).link h outer = .live base inner := rfl

theorem plain (h : HeapState) (active : Bool) :
    (hooks active).link h base = .ordinary := rfl

theorem Installed.passive_keys (ok : Installed false h) (node : h.node base = some o) :
    (ops false).base.keys h outer = some (.normal o.ownKeys,
      record h (.lookup (key "ownKeys") none)) := by
  have missing : (hooks false).lookup h inner .keys =
      (.normal none,record h (.lookup (key "ownKeys") none)) := ok.absent (m := .keys) rfl
  change Proxies.keys (hooks false) h outer = _
  rw [Proxies.keys,Proxies.forwarded (direct _ _) (plain _ _) missing]
  have post : (record h (.lookup (key "ownKeys") none)).node base = some o := node
  rw [post]
  rfl

theorem Installed.passive_own (ok : Installed false h) (node : h.node base = some o) (k : Key) :
    (ops false).base.own h outer k = some (.normal (o.own k),
      record h (.lookup (key "getOwnPropertyDescriptor") none)) := by
  have missing : (hooks false).lookup h inner .own =
      (.normal none,record h (.lookup (key "getOwnPropertyDescriptor") none)) :=
    ok.absent (m := .own) rfl
  change Proxies.own (hooks false) h outer k = _
  rw [Proxies.own,Proxies.forwarded (direct _ _) (plain _ _) missing]
  have post : (record h (.lookup (key "getOwnPropertyDescriptor") none)).node base = some o := node
  rw [post]
  rfl

theorem Installed.active_keys (ok : Installed true h) (node : h.node base = some o) :
    (ops true).base.keys h outer =
      Proxies.validate base (returnNames (record h (.lookup (key "ownKeys") (some keysFn))) o)
        Proxies.honorsKeys := by
  change Proxies.keys (hooks true) h outer = _
  rw [Proxies.keys,Proxies.trapped_after_lookup (direct _ _) (plain _ _) ok.keys]
  change Proxies.validate base (listTrap _ _ _ _) _ = _
  have post : (record h (.lookup (key "ownKeys") (some keysFn))).node base = some o := node
  rw [listTrap,ite_eq_left (by rfl),post]

def ownLog (h : HeapState) (k : Key) (o : Object) :=
  record (record h (.lookup (key "getOwnPropertyDescriptor") (some ownFn))) (.descriptor k (o.own k))

theorem Installed.active_own (ok : Installed true h) (node : h.node base = some o) (k : Key) :
    (ops true).base.own h outer k = Proxies.finishReport (hooks true) k o (ownLog h k o)
      (((o.own k).map Proxies.Report.full).getD .missing) := by
  have after : (ownLog h k o).node base = some o := node
  apply Proxies.own_normal (direct _ _) (plain _ _) ok.own _ after
  change descriptorTrap (record h (.lookup (key "getOwnPropertyDescriptor") (some ownFn))) ownFn inner base k = _
  have hit : (record h (.lookup (key "getOwnPropertyDescriptor") (some ownFn))).node base =
      some o := node
  rw [descriptorTrap,ite_eq_left (by rfl),hit]
  rfl

def getLog (h : HeapState) (k : Key) (v : V) :=
  record (record h (.lookup (key "get") (some readFn))) (.get k v)

theorem Installed.active_read (ok : Installed true h) (node : h.node base = some o)
    (hit : o.own k = some (.fresh v)) :
    (ops true).base.read h outer k = some (.normal v,getLog h k v) := by
  have after : (getLog h k v).node base = some o := node
  have reply : (hooks true).read (record h (.lookup (key "get") (some readFn)))
      readFn inner base k (.object outer) = (.normal v,getLog h k v) := by
    have atLookup : (record h (.lookup (key "get") (some readFn))).node base = some o := node
    change readTrap (record h (.lookup (key "get") (some readFn))) readFn inner base k (.object outer) = _
    rw [readTrap,ite_eq_left (by rfl),atLookup]
    dsimp only [Option.bind]
    rw [hit]
    rfl
  change Proxies.get (hooks true) noCall h outer k (.object outer) = _
  rw [Proxies.read_normal (direct _ _) (plain _ _) ok.read reply after noCall,hit]
  rfl
end JsProof.Test262.EnumerateTraps
