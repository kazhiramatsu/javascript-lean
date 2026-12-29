import Test262LiteralCopyOrder
import Test262LiteralMethod
import Test262PropertyHelper

/-!
Proxy hooks for a fresh target, a handler with fixed own traps, and an ordinary literal destination. Two distinct symbols retain identity in array spread, property access and comparison. A reported descriptor is complete and read-only. The get trap returns the separately bound value. Both trap-side arrays are part of the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralCopy
open Objects
open GeneratorMeta (V key num str flag ascii unpack repack)
open Values (Text)
inductive Form where
  | restOrder | spreadOrder | spreadExisting | restExcluded | restEnumerable | spreadEnumerable
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  form : Form
  original : Text := []
  report : Text := []
  actual : Text := []
  deriving DecidableEq, Repr, Lean.ToExpr

def property : Form → Bool
  | .restEnumerable | .spreadEnumerable => true
  | _ => false

def one : Key := .symbol 1
def two : Key := .symbol 2
def order := [one,key "foo",key "0"]
def hide := [one,key "dontEnumString",key "0"]
def expose := [two,key "enumerableString",key "1"]
def outside := [one,key "excludedString",key "0"]
def inside := [two,key "includedString",key "1"]

def listed : Form → List Key
  | .restExcluded => outside ++ inside
  | .restEnumerable | .spreadEnumerable => hide ++ expose
  | _ => order

def exclude : Form → List Key
  | .restExcluded => outside
  | _ => []

def wanted : Form → List Key
  | .restExcluded => inside
  | f => listed f

def picks (f : Form) := if property f then expose else []

def text (s : Text) : V := .primitive (.text s)

def report (p : Program) (k : Key) : Option Descriptor :=
  if property p.form then
    let fields : Objects.Properties.Fields := {
      value := some (text p.report), writable := some false,
      enumerable := some (decide (k ∈ expose)), configurable := some true}
    some fields.complete
  else none

theorem report_values (p : Program) (k : Key) (probe : property p.form = true) :
    report p k = some (.data (text p.report) false (decide (k ∈ expose)) true) := by
  rw [report,ite_eq_left probe]; rfl

theorem access_filter (p : Program) :
    (Copy.retaining (exclude p.form) (listed p.form)).filter
        (fun k => (report p k).any Descriptor.enumerable) = picks p.form := by
  cases p with
  | mk kind original report actual => cases kind <;> rfl

theorem descriptor_filter (f : Form) : Copy.retaining (exclude f) (listed f) = wanted f := by
  cases f <;> rfl

structure Memory where
  snapshots : Nat := 0
  own : List Key := []
  gets : List Key := []

abbrev Store := Heap Memory
def target := 1
def handler := 2
def proxy := 3
def ownTrap := 4
def keysTrap := 5
def getTrap := 6
def dest := 7

def plain : Object := {prototype := some 0}

def base (f : Form) : Store :=
  let a := plain.put (key "getOwnPropertyDescriptor") (.fresh (.object ownTrap))
  let a := if property f then a.put (key "get") (.fresh (.object getTrap)) else a
  let a := a.put (key "ownKeys") (.fresh (.object keysTrap))
  ⟨[{},plain,a,{},plain,plain,plain],{}⟩

def calls : Objects.Calls Memory := fun _ _ _ h => (.typeError,h)

def methodName : Proxies.Method → Option Key
  | .keys => some (key "ownKeys")
  | .own => some (key "getOwnPropertyDescriptor")
  | .read => some (key "get")
  | _ => none

def lookupTrap (h : Store) (id : ObjectId) (m : Proxies.Method) :
    Objects.Outcome Memory (Option ObjectId) :=
  match methodName m,h.node id with
  | some k,some o => match o.own k with
    | none => (.normal none,h)
    | some (.data (.object f) ..) => (.normal (some f),h)
    | _ => (.typeError,h)
  | _,_ => (.typeError,h)

def snapshot (h : Store) : Store :=
  {h with extra := {h.extra with snapshots := h.extra.snapshots+1}}

def recordOwn (h : Store) (k : Key) : Store :=
  {h with extra := {h.extra with own := h.extra.own ++ [k]}}

def recordGet (h : Store) (k : Key) : Store :=
  {h with extra := {h.extra with gets := h.extra.gets ++ [k]}}

def hooks (p : Program) : Proxies.Hooks Memory := {
  Proxies.inert with
  link := fun _ id => if id == proxy then .live target handler else .ordinary
  lookup := lookupTrap
  keys := fun h f r t =>
    if f == keysTrap && r == handler && t == target then (.normal (listed p.form),snapshot h)
    else (.typeError,h)
  own := fun h f r t k =>
    if f == ownTrap && r == handler && t == target then
      (.normal (match report p k with | none => .missing | some d => .full d),recordOwn h k)
    else (.typeError,h)
  read := fun h f r t k v =>
    if f == getTrap && r == handler && t == target && decide (v = .object proxy) then
      (.normal (text p.actual),recordGet h k)
    else (.typeError,h) }

def ops (p : Program) := Proxies.methods (hooks p) calls

theorem allowed (form : Form) : Proxies.honorsKeys plain (listed form) = true := by
  cases form <;> rfl

theorem distinct (form : Form) : (listed form).Nodup :=
  ((Proxies.honorsKeys_iff plain _).mp (allowed form)).1

theorem repeated_rejected (a : Key) (xs : List Key) : Proxies.honorsKeys plain (a::a::xs) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have nodup := ((Proxies.honorsKeys_iff plain _).mp ok).1
  exact (List.nodup_cons.mp nodup).1 (.head _)

end JsProof.Test262.LiteralCopy
