import Test262RelationOrderRealm

/-!
GetValue resolves script bindings before the other operand starts. Abrupt completions carry the store at the point of failure. The noStrict subset admits creation of a global property by assignment to a fresh name. All admitted identifiers are distinct from the harness globals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects

def bind (h : Store) (id : String) (v : V) : Store :=
  {h with extra := {h.extra with env := (id,v)::h.extra.env}}

def find (name : String) : List (String × V) → Option V
  | [] => none
  | (id,v)::rest => if id = name then some v else find name rest

def lookup (h : Store) (name : String) := find name h.extra.env

theorem binding (h : Store) (id : String) (v : V) :
    lookup (bind h id v) id = some v := by
  unfold lookup bind
  rw [find,ite_eq_left rfl]

def place (h : Store) (o : Object) : Outcome State V :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def throwing (h : Store) (prototype : ObjectId) : Outcome State V :=
  let (i,t) := h.allocate {prototype := some prototype}
  (.throwValue (.object i),t)

def reference (h : Store) (name : String) : Option (Outcome State V) :=
  match root name with
  | some id => some (.normal (.object id),h)
  | none =>
    if localName name then
      match lookup h name with
      | some v => some (.normal v,h)
      | none => some (throwing h 17)
    else none

def closure (h : Store) (body : Body) : ObjectId × Store :=
  let fn := h.nodes.length
  let (_,t) := h.allocate {prototype := some 10, properties :=
    [(key "prototype",.data (.object (fn+1)) true false false)]}
  let (_,u) := t.allocate {prototype := some 9, properties := [(key "constructor",prop (.object fn))]}
  (fn,{u with extra := {u.extra with functions := (fn,body)::h.extra.functions}})

def userInit (h : Store) (i : ObjectId) (body : Body) : Option (Outcome State V) := do
  let (.normal p,t) ← read h i (key "prototype") | none
  guard (p ≠ Objects.Value.object 20)
  let prototype := match p with
    | .object p => p
    | _ => 9
  let (obj,t) := t.allocate {prototype := some prototype}
  match body with
  | .throwing s => pure (.throwValue (.primitive (.text s)),t)
  | .empty | .zero => pure (.normal (.object obj),t)
  | .field field value => pure (.normal (.object obj),← write t obj (key field) (.primitive value))
  | .param => pure (.normal (.object obj),← write t obj (key "name") .undef)

def construct (h : Store) (fn : String) : Option (Outcome State V) := do
  let out ← reference h fn
  Outcome.bind out fun v t => do
    let .object i := v | none
    guard (i ≠ 1)
    if i ≤ 8 then pure (place t {prototype := some (i+9)})
    else userInit t i (← t.extra.functions.lookup i)

def applyRoot (h : Store) (name : String) (arg : Datum) : Option (Outcome State V) := do
  let i ← root name
  match i,arg with
  | 3,.number _ | 4,.text _ | 5,.flag _ => pure (.normal (.primitive arg),h)
  | 6,.text _ | 7,.text _ | 8,.text _ =>
    pure (place h {prototype := some (i+9), properties := [(key "message",prop (.primitive arg))]})
  | _,_ => none

def invoke (h : Store) (name : String) : Option (Outcome State V) := do
  let out ← reference h name
  Outcome.bind out fun fn t => do
    let .object id := fn | none
    match t.extra.functions.lookup id with
    | some (.throwing s) => pure (.throwValue (.primitive (.text s)),t)
    | some .zero => pure (.normal (num 0),t)
    | some .empty => pure (.normal .undef,t)
    | _ => none

def atom (h : Store) : Atom → Option (Outcome State V)
  | .literal d => some (.normal (.primitive d),h)
  | .name name => reference h name
  | .fresh data =>
    let fields := match data with
      | none => []
      | some (name,s) => [(key name,Descriptor.fresh (.primitive (.text s)))]
    some (place h {prototype := some 9,properties := fields})
  | .array => some (place h {prototype := some 11})
  | .closure body =>
    let (i,t) := closure h body
    some (.normal (.object i),t)
  | .call name => invoke h name
  | .construct name => construct h name
  | .apply name arg => applyRoot h name arg

def term (h : Store) : Term → Option (Outcome State V)
  | .atom a => atom h a
  | .assign id expr tail => do
    let out ← atom h expr
    Outcome.bind out fun v t =>
      if t.extra.sloppy || (lookup t id).isSome then atom (bind t id v) tail
      else some (throwing t 17)

theorem assigned {h t : Store} {id : String} {expr tail : Atom} {v : V}
    (ok : atom h expr = some (.normal v,t))
    (existsOrLoose : t.extra.sloppy || (lookup t id).isSome) :
    term h (.assign id expr tail) = atom (bind t id v) tail := by
  rw [term,ok]
  change (if t.extra.sloppy || (lookup t id).isSome then _ else _) = _
  rw [ite_eq_left existsOrLoose]

theorem unbound {h : Store} {id : String} (global : root id = none)
    (known : localName id = true) (absent : lookup h id = none) :
    term h (.atom (.name id)) = some (throwing h 17) := by
  simp only [term,atom,reference,global,known,ite_true,absent]

end JsProof.Test262.RelationOrder
