import Test262EnumerateTraps

/-!
A fresh GetMethod on the outer handler performs a genuine [[Get]] on
the inner proxy, with the inner proxy as receiver. Both branches preserve
the handler installation and emit exactly one lookup observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
def table (active : Bool) : Object := if active then methods else {}

structure Installed (active : Bool) (h : HeapState) : Prop where
  methodsSlot : h.node handler = some (table active)
  checkerSlot : h.node checker = some (prop {} "get" checkFn)

variable {active : Bool} {h t : HeapState} {k : Key} {m : Proxies.Method}
  {fn : ObjectId} {vs : List V} {j : ObjectId}

theorem realm_installed (active : Bool) (o : Object) : Installed active (realm active o) :=
  ⟨rfl,rfl⟩

theorem Installed.recorded (ok : Installed active h) (event : Event) :
    Installed active (record h event) := ⟨ok.methodsSlot,ok.checkerSlot⟩

theorem Installed.created (ok : Installed active h)
    (made : Objects.Enumerate.create arrayFactory h vs = some (j,t)) :
    Installed active t :=
  ⟨(Objects.Enumerate.created made).preserves ok.methodsSlot,
    (Objects.Enumerate.created made).preserves ok.checkerSlot⟩

theorem Installed.guard (ok : Installed active h) :
    (innerHooks active).lookup h checker .read = (.normal (some checkFn),h) := by
  change checkLookup h checker .read = _
  rw [checkLookup,ok.checkerSlot]
  rfl

theorem Installed.absent (ok : Installed false h) (valid : nameOf m = some k) :
    select false h inner m = (.normal none,record h (.lookup k none)) := by
  have direct : (innerHooks false).link h inner = .live handler checker := rfl
  have plain : (innerHooks false).link h handler = .ordinary := rfl
  have answer : (innerHooks false).read h checkFn checker handler k (.object inner) =
      (.normal .undef,record h (.lookup k none)) := rfl
  have node := (ok.recorded (.lookup k none)).methodsSlot
  have got := Proxies.read_normal direct plain ok.guard answer node noCall
  rw [select,valid]
  dsimp only
  rw [got]
  rfl

theorem Installed.present (ok : Installed true h) (valid : nameOf m = some k)
    (hit : methods.own k = some (.fresh (.object fn))) :
    select true h inner m = (.normal (some fn),record h (.lookup k (some fn))) := by
  have direct : (innerHooks true).link h inner = .live handler checker := rfl
  have plain : (innerHooks true).link h handler = .ordinary := rfl
  have answer : (innerHooks true).read h checkFn checker handler k (.object inner) =
      (.normal (.object fn),record h (.lookup k (some fn))) := by
    change inspect true h checkFn checker handler k (.object inner) = _
    have found : h.node handler = some methods := ok.methodsSlot
    rw [inspect,ite_eq_left (by rfl),ite_eq_left (by rfl),found]
    dsimp only [Option.bind]
    rw [hit]
    rfl
  have node : (record h (.lookup k (some fn))).node handler = some methods := ok.methodsSlot
  have got := Proxies.read_normal direct plain ok.guard answer node noCall
  rw [select,valid]
  dsimp only
  rw [got,hit]
  rfl

theorem Installed.keys (ok : Installed true h) :
    (hooks true).lookup h inner .keys =
      (.normal (some keysFn),record h (.lookup (key "ownKeys") (some keysFn))) :=
  ok.present (m := .keys) rfl rfl

theorem Installed.own (ok : Installed true h) :
    (hooks true).lookup h inner .own = (.normal (some ownFn),
      record h (.lookup (key "getOwnPropertyDescriptor") (some ownFn))) :=
  ok.present (m := .own) rfl rfl

theorem Installed.read (ok : Installed true h) :
    (hooks true).lookup h inner .read =
      (.normal (some readFn),record h (.lookup (key "get") (some readFn))) :=
  ok.present (m := .read) rfl rfl
end JsProof.Test262.EnumerateTraps
