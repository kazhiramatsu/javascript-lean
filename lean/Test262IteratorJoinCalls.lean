import Test262IteratorJoinRealm
import Test262SymbolIdentity

/-!
Callbacks accept only the expected receiver and argument count.
The receiver's private cursor belongs to the array values iterator.
The literal next methods use the Script counter, which is distinct
from the cursor. A callback outside this family poisons its world,
including when a pending throw supersedes an abrupt return method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def stuck (h : Memory) : Response :=
  (.typeError,{h with extra:={h.extra with invalid:=true}})

def log (h : Memory) (s : Text) : Memory :=
  {h with extra:={h.extra with effects:=h.extra.effects ++ [s]}}

def produce (h : Memory) (v : V) (done : Bool) : Response :=
  let (i,t) := IteratorResult.create h 0 v done
  (.normal (.object i),t)

def bump (h : Memory) : Memory :=
  {h with extra:={h.extra with calls:=h.extra.calls+1}}

def literalNext (h : Memory) : Next → Response
  | .raises => raised h
  | .invalid => (.normal (.primitive .null),h)
  | .count limit x =>
    let t := bump h
    if t.extra.calls > limit then produce t .undef true
    else produce t x.value false
  | .sequence _ x y =>
    let t := bump h
    if t.extra.calls = 1 then produce t x.value false
    else if t.extra.calls = 2 then produce t y.value false
    else produce t .undef true
  | _ => stuck h

def getterNext (h : Memory) : Next → Response
  | .getter => (.normal .undef,{h with extra:={h.extra with gotNext:=true}})
  | .getterError => raised h
  | .sequence marker .. => (.normal (.object nextFn),log h marker)
  | _ => stuck h

def arrayOps : Indexed.Ops State := Indexed.plain ⟨0,arrayProto⟩
def arrayNext (h : Memory) : Response :=
  match Indexed.next arrayOps ⟨h,h.extra.cursor⟩ with
  | none => stuck h
  | some (i,w) => (.normal (.object i),{w.heap with extra:={w.heap.extra with cursor:=w.cursor}})

theorem array_step {h i t} (ok : arrayNext h = (.normal (.object i),t)) :
    ∃ w, Indexed.Step arrayOps ⟨h,h.extra.cursor⟩ (i,w) ∧
      t = {w.heap with extra:={w.heap.extra with cursor:=w.cursor}} := by
  rw [arrayNext] at ok
  split at ok
  · cases ok
  next j w step =>
    cases ok
    exact ⟨w,Indexed.step_iff.mp step,rfl⟩

def convert (h : Memory) : Conversion → Response
  | .raises => raised h
  | .single v =>
    if h.extra.called then raised h
    else (.normal (.primitive (.text v)),{h with extra:={h.extra with called:=true}})
  | .logged marker v => (.normal (.primitive (.text v)),log h marker)
  | .absent => stuck h

def dispatch (p : Program) (h : Memory) (fn : ObjectId) : Response :=
  match p.init with
  | .object src =>
    if fn = nextFn then literalNext h src.next
    else if fn = nextGet then getterNext h src.next
    else if fn = closeFn then (.normal .undef,{h with extra:={h.extra with calledReturn:=true}})
    else if fn = closeGet then (.normal .undef,{h with extra:={h.extra with gotReturn:=true}})
    else stuck h
  | _ => if fn = nextFn then arrayNext h else stuck h

def call (p : Program) : Calls State := fun fn self args h =>
  match self,args with
  | .object recv, [] =>
    if fn = textFn then
      if recv = coercibleId then convert h p.conversion else stuck h
    else if h.extra.receiver = some recv then dispatch p h fn
    else stuck h
  | _,_ => stuck h

def hooks (p : Program) : Hooks State :=
  ⟨call p,fun _ f => decide (f = nextFn ∨ f = closeFn ∨ f = textFn)⟩

def coercion (p : Program) : Objects.Conversion.Operations State where
  get h i k := Objects.get (call p) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object i => (hooks p).callable h i
    | _ => false
  call h v self args := match v with
    | .object i => some (call p i self args h)
    | _ => none

def primitive (h : Memory) : V → Option (Outcome State Text)
  | .symbol _ => some (.typeError,h)
  | v => do return (.normal (← CallbackScripts.stringPart v),h)

def text (p : Program) (h : Memory) (v : V) : Option (Outcome State Text) := do
  let result ← Objects.Conversion.Exotic.run (coercion p)
    Symbols.Constant.toPrimitive.id h (some .string) v
  Outcome.bind result (fun x t => primitive t x)

def ops (p : Program) : Join.Ops State := ⟨hooks p,text p⟩

theorem conversion {p h v out} (ok : text p h v = some out) :
    ∃ result, Objects.Conversion.Exotic.Converts (coercion p)
      Symbols.Constant.toPrimitive.id h (some .string) v result ∧
      Outcome.bind result (fun x t => primitive t x) = some out := by
  obtain ⟨_,read,done⟩ := unpack ok
  exact ⟨_,Objects.Conversion.Exotic.run_iff.mp read,done⟩

end JsProof.Test262.IteratorJoin
