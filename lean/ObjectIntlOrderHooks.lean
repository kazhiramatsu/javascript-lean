import ObjectIntlOrderTrace
import ObjectIntlGetterFrame

/-!
A getter appends to an isolated dense log, returns a fresh wrapper
with its own toString method, or raises a fresh CustomError or a poison
string. All conversions dispatch through ordinary Get and ToPrimitive.
No method identity is shared between properties or wrappers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Order
open Values (Text)

inductive Body where
  | supply (read call reply : Text)
  | record (read : Text)
  | custom
  | poison (message : Text)
  deriving Repr, Lean.ToExpr

structure Property where
  name : String
  body : Body
  deriving Repr, Lean.ToExpr

structure Closure where
  receiver : ObjectId
  method : ObjectId
  log : Text
  result : Text

structure State where
  events : List Text := []
  active : Option Closure := none

abbrev Store := Heap State

def log (h : Store) (name : Text) : Store :=
  {h with extra:={events:=h.extra.events ++ [name]}}

def table : Nat → List Property → Object
  | _,[] => {prototype:=some 0}
  | n,p::ps => (table (n+1) ps).put (field p.name) (.accessor (some n) none true true)

def unique : List Property → Bool
  | [] => true
  | p::ps => !(ps.any (fun q => decide (q.name = p.name))) && unique ps

def action : List Property → Nat → Option Body
  | [],_ => none
  | p::_,0 => some p.body
  | _::ps,n+1 => action ps n

def initial (ps : List Property) : Store :=
  ⟨[{},table 4 ps,constructor 3 true,errorParent 2] ++ ps.map (fun _ => ({} : Object)),{}⟩

def wrapper (method : ObjectId) : Object :=
  {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object method))]}

def execute (h : Store) : Body → Outcome State Value
  | .record event => (.normal .undef,log h event)
  | .poison message => (.throwValue (.primitive (.text message)),h)
  | .custom => (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 3}).2)
  | .supply event converted result =>
    let i := h.nodes.length
    let next := (((log h event).allocate (wrapper (i+1))).2.allocate {}).2
    let capture : Closure := ⟨i,i+1,converted,result⟩
    (.normal (.object i),{next with extra:={next.extra with active:=some capture}})

def getters (ps : List Property) : Calls State := fun id receiver args h =>
  if id ≥ 4 ∧ receiver = .object 1 ∧ args = [] then
    match action ps (id-4) with
    | some body => execute h body
    | none => (.typeError,h)
  else (.typeError,h)

def conversion (ps : List Property) : Conversion.Operations State where
  get h i k := get (getters ps) h i k (.object i) 2
  callable h fn := h.extra.active.any fun info => decide (fn = .object info.method)
  call h fn this args := do
    let info ← h.extra.active
    guard (fn = .object info.method ∧ this = .object info.receiver ∧ args = [])
    return (.normal (.primitive (.text info.result)),log h info.log)

def noNumbers : Strings.Codec :=
  ⟨fun _ => none,fun _ => none,fun _ => none⟩

def hooks (id : SymbolId) (ps : List Property) : Hooks State where
  read h name := get (getters ps) h 1 (field name) (.object 1) 2
  ops := ⟨noNumbers,conversion ps,id,fun _ _ => none⟩

theorem ordinary {ps : List Property} {id : SymbolId} {h : Store} {k out}
    (ok : (hooks id ps).read h k = some out) :
    Get (getters ps) h 1 (field k) (.object 1) 2 out := get_iff.mpr ok

theorem called {ps : List Property} {h : Store} {fn self args out}
    (step : (conversion ps).call h fn self args = some out) :
    ∃ c, h.extra.active = some c ∧ fn = .object c.method ∧ self = .object c.receiver ∧
    args = [] ∧ out = (.normal (.primitive (.text c.result)),log h c.log) := by
  rw [conversion] at step
  obtain ⟨c,here,ok⟩ := Assign.bind_some_iff.mp step
  rw [guard] at ok
  split at ok
  next argsOK =>
    cases ok
    exact ⟨c,here,argsOK.1,argsOK.2.1,argsOK.2.2,rfl⟩
  next => cases ok

end JsProof.Objects.Intl.Options.Order
