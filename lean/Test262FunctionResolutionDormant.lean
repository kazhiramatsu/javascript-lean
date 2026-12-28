import Test262FunctionResolutionEffects

/-!
Deleting a fresh global Script declaration and a non-deletable local declaration both return false in sloppy code. Separate dormant functions retain body tags without running any declaration or operation in their bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter setup declare invoke bodyAt World Closure)
open VariableGlobal (value global store erase world)
open VariableHoist (populate allocate reserve)

namespace Binding

/-- The closure captures an environment location. The value of ALIVE
is read when called, after the outer implicit global assignment. -/
structure Record where
  globals : Object
  locals : Env := []
  functions : List ObjectId := []

def initial (inside : Bool) : Record :=
  ⟨store (if inside then "__cont" else "__func") (.object 5),[],[5]⟩

def entered (inside : Bool) (r : Record) : Record :=
  if inside then {r with locals := [("__func",.object 7)],functions := 7::r.functions} else r

def instantiate (inside : Bool) := entered inside (initial inside)

def outer (r : Record) (x : V) : Option Record := do
  pure {r with globals := ← LexicalDynamic.put r.globals (key "ALIVE") x}

def lookup (r : Record) :=
  FunctionReturn.fetch "__func" r.locals <|> value r.globals (.name "__func")

def call (r : Record) : Option V := do
  let .object i ← lookup r | none
  guard (r.functions.contains i)
  value r.globals (.name "ALIVE")

def remove (strict : Bool) (r : Record) : Option (Bool × Record) := do
  guard (!strict)
  if (FunctionReturn.fetch "__func" r.locals).isSome then
    -- Function-scoped declarative bindings are non-deletable.
    pure (false,r)
  else
    let (.normal status,t) ← erase r.globals (.name "__func") | none
    let g ← t.node 0
    pure (status,{r with globals := g})

theorem order (inside x) :
    (outer (initial inside) x).map (entered inside) = outer (instantiate inside) x := by
  cases inside <;> rfl

def run (strict inside : Bool) (x : V) : Option (List V) := do
  let g ← outer (initial inside) x
  let (del,u) ← remove strict (entered inside g)
  pure [flag del,← call u]

theorem declaration (inside x) :
    let r := instantiate inside
    call r = none ∧
    (∃ t, outer r x = some t ∧ lookup r = lookup t ∧
      t.globals.own (key "ALIVE") = some (.data x true true true) ∧
      remove false t = some (false,t) ∧ call t = some x) ∧
    run false inside x = some [flag false,x] ∧ run true inside x = none := by
  cases inside <;> exact ⟨rfl,⟨_,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem global_locked (x) :
    ∃ t, outer (instantiate false) x = some t ∧
      erase t.globals (.name "__func") = some (.normal false,world t.globals) :=
  ⟨_,rfl,rfl⟩

theorem local_only (x) :
    ∃ t, outer (instantiate true) x = some t ∧
      t.globals.own (key "__func") = none ∧
      FunctionReturn.fetch "__func" t.locals = some (.object 7) := ⟨_,rfl,rfl,rfl⟩

end Binding

namespace Dormant

inductive Body
  | text (s : Text)
  | name
  | number
  | add
  | external
  | unicode
  | inner

structure Store where
  globals : Object := {}
  registry : List (ObjectId × Body) := []

def register (h : Heap Store) (x : String) (body : Body) : Heap Store :=
  let (i,t) := FunctionNew.ordinary h x 0
  let g := h.extra.globals.put (key x) (.data (.object i) true true false)
  {t with extra := ⟨g,(i,body)::h.extra.registry⟩}

def install (h : Heap Store) : List (String × Body) → Heap Store
  | [] => h
  | (x,b)::rest => install (register h x b) rest

def typeOf (h : Heap Store) (x : String) : Option V := do
  match h.extra.globals.own (key x) with
  | none => pure (str "undefined")
  | some (.data (.object i) ..) =>
    guard (h.extra.registry.any (fun pair => pair.1 == i))
    pure (str "function")
  | _ => none

def entries (s : Text) : List (String × Body) :=
  [("__func",.text s),("__func__2",.name),("__func__3",.number),("__func__4",.add),
    ("__func__5",.external),("__func__6",.unicode)]

def setupAll (s : Text) := install (FunctionNew.base {}) (entries s)

def run (s : Text) : Option (List V) := do
  let h := setupAll s
  pure [← typeOf h "__func",← typeOf h "__func__2",← typeOf h "__func__3",
        ← typeOf h "__func__4",← typeOf h "__func__5",← typeOf h "__func__6"]

def nested : Option (List V) := do
  let h := register (FunctionNew.base {}) "__func" .inner
  pure [← typeOf h "__func",← typeOf h "__gunc"]

theorem uncalled (s : Text) :
    run s = some (List.replicate 6 (str "function")) ∧
    (setupAll s).nodes.length = 16 ∧
    (setupAll s).extra.globals.own (key "B") = none ∧
    (setupAll s).extra.globals.own (key "inc") = none ∧
    nested = some [str "function",str "undefined"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Dormant

end JsProof.Test262.FunctionResolution
