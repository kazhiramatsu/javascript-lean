import Test262StringForm
import Test262StringSplitOrderTerms
import Test262StringFactoryStart
import ObjectStringTransition

/-! Closed primitive conversion methods first assign true to a live
boolean variable. A successful return may produce a fresh object.
On an inherited lookup the this value is still the original instance. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringVisit
open Objects
open StringScripts (World State Binding)
open StringSplitOrder (Body)

structure Closure where
  flag : String
  result : Body
  deriving Lean.ToExpr

abbrev Registry := List (ObjectId × Closure)

def find (ms : Registry) : Objects.Value → Option Closure
  | .object i => (ms.find? (fun p => p.1 == i)).map Prod.snd
  | _ => none

def binding (name : String) (b : Bool) : Binding :=
  ⟨name,.primitive (.flag b),false⟩

def write (h : World) (name : String) : World :=
  {h with extra := {h.extra with
    locals := binding name true :: h.extra.locals
    ticks := name :: h.extra.ticks}}

def call (ms : Registry) (receiver : ObjectId) (h : World)
    (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let c ← find ms f
  if self = .object receiver ∧ args = [] then
    let .primitive (.flag _) ← h.extra.read c.flag | none
    return StringSplitOrder.invoke (write h c.flag) c.result
  else none

def ops (ms : Registry) (i : ObjectId) : Strings.Ops State :=
  {StringScripts.operations with
    conversion.callable := fun h v => (find ms v).isSome || StringScripts.callable h v
    conversion.call := call ms i
    isRegExp := fun _ _ => none}

def Called (ms : Registry) (i : ObjectId) (h : World) (f self : Objects.Value)
    (args : List Objects.Value) (out : Outcome State Objects.Value) :=
  ∃ c b, find ms f = some c ∧ self = .object i ∧ args = [] ∧
    h.extra.read c.flag = some (.primitive (.flag b)) ∧
    out = StringSplitOrder.invoke (write h c.flag) c.result

theorem call_iff : call ms i h f self args = some out ↔ Called ms i h f self args out := by
  constructor
  · intro ok
    obtain ⟨c,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes =>
      obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp rest
      split at done
      next =>
        cases done
        exact ⟨c,_,hit,yes.1,yes.2,read,rfl⟩
      next => cases done
    next => cases rest
  · rintro ⟨c,b,hit,rfl,rfl,read,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨c,hit,?_⟩
    rw [ite_eq_left (And.intro rfl rfl),read]
    rfl

theorem attempted (read : StringScripts.lookup h i k = some (.normal f,t))
    (hit : find ms f = some ⟨name,exit⟩)
    (bound : t.extra.read name = some (.primitive (.flag b))) :
    Conversion.Attempts (ops ms i).conversion h i k
      ((StringSplitOrder.invoke (write t name) exit).map Conversion.candidate) := by
  have callable : (ops ms i).conversion.callable t f = true := by
    change ((find ms f).isSome || _) = true
    rw [hit]; rfl
  exact .called (v:=f) (t:=t) read callable
    (call_iff.mpr ⟨_,b,hit,rfl,rfl,bound,rfl⟩)

theorem immediate (read : StringScripts.lookup h i Conversion.toStringKey = some (.normal f,t))
    (hit : find ms f = some ⟨name,.give d⟩)
    (bound : t.extra.read name = some (.primitive (.flag b))) :
    Conversion.Ordinary (ops ms i).conversion h i .string
      (.normal (.primitive d),write t name) :=
  .immediate (attempted read hit bound)

theorem thrown (read : StringScripts.lookup h i Conversion.toStringKey = some (.normal f,t))
    (hit : find ms f = some ⟨name,.error⟩)
    (bound : t.extra.read name = some (.primitive (.flag b))) :
    Conversion.Ordinary (ops ms i).conversion h i .string
      (StringScripts.raiseError (write t name)) :=
  .thrown (attempted read hit bound)

def afterFresh (t : World) (name : String) :=
  ((write t name).allocate (StringScripts.proto 0)).2

theorem fallback (read : StringScripts.lookup h i Conversion.toStringKey = some (.normal f,t))
    (hit : find ms f = some ⟨name,.fresh⟩)
    (bound : t.extra.read name = some (.primitive (.flag b)))
    (next : StringScripts.lookup (afterFresh t name) i Conversion.valueOfKey = some (.normal g,u))
    (found : find ms g = some ⟨other,exit⟩)
    (live : u.extra.read other = some (.primitive (.flag d))) :
    Conversion.Ordinary (ops ms i).conversion h i .string
      (Conversion.finish ((StringSplitOrder.invoke (write u other) exit).map Conversion.candidate)) :=
  .fallback (t := afterFresh t name) (attempted read hit bound) (attempted next found live)

theorem both_objects (read : StringScripts.lookup h i Conversion.toStringKey = some (.normal f,t))
    (hit : find ms f = some ⟨name,.fresh⟩)
    (bound : t.extra.read name = some (.primitive (.flag b)))
    (next : StringScripts.lookup (afterFresh t name) i Conversion.valueOfKey = some (.normal g,u))
    (found : find ms g = some ⟨other,.fresh⟩)
    (live : u.extra.read other = some (.primitive (.flag d))) :
    Conversion.Ordinary (ops ms i).conversion h i .string (.typeError,afterFresh u other) :=
  fallback read hit bound next found live

end JsProof.Test262.StringVisit
