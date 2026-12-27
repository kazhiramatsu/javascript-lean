import Test262StringSplitRealm

/-! The ECMA-262 (2025) protocol gate. Primitive separators pass through
GetV with the primitive as receiver. The RegExp branch dispatches to
one specific inherited built-in with the subject and limit as arguments.
Only the string projection of the intrinsic fresh sticky matcher escapes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplit
open Objects
open Values (Text Datum)
open StringScripts (State World getter)

def primitiveGet (h : World) (v : Objects.Value) (k : Key) :
    Option (Outcome State Objects.Value) := do
  let box ← Boxing.run StringEdition.boxing h .valueOf v
  let .normal i := box.result | none
  Objects.get getter box.heap i k v 3

def dispatch : Strings.Protocol.Ops State :=
  ⟨StringCalls.ops,StringEdition.symbol,primitiveGet⟩

def request (r v : Objects.Value) (d : Datum) : Strings.Protocol.Input :=
  ⟨.split,r,v,.primitive d⟩

def regexp : Object := StringScripts.proto 25
  [(PrimitiveHome.key "lastIndex",.data (.primitive (.number .posZero)) true false false)]

def gate (h : World) (r : Objects.Value) (sep : Separator) (d : Datum) : Option World := do
  if Strings.nullish r then none else
    match sep with
    | .plain v =>
      let (.normal none,t) ← Strings.Protocol.run .es2025 dispatch
        (request r (.primitive v) d) h | none
      return t
    | .regexp _ =>
      let (i,t) := h.allocate regexp
      let (.normal f,u) ← Strings.Protocol.getV dispatch t (request r (.object i) d) | none
      if f = regexpFn then return u else none

inductive Gate (h : World) (r : Objects.Value) (d : Datum) : Separator → World → Prop where
  | plain : Strings.nullish r = false → Strings.Protocol.Executed .es2025 dispatch
      (request r (.primitive v) d) h (.normal none,t) → Gate h r d (.plain v) t
  | regexpCall : Strings.nullish r = false → h.allocate regexp = (i,t) →
      Get getter t i symbolKey (.object i) 3 (.normal regexpFn,u) →
      (request r (.object i) d).actuals = [r,.primitive d] → Gate h r d (.regexp p) u

theorem gated (ok : gate h r sep d = some u) : Gate h r d sep u := by
  unfold gate at ok
  split at ok
  next => cases ok
  next valid =>
    have safe := Bool.eq_false_iff.mpr valid
    cases sep with
    | plain =>
      obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
      split at rest
      next => cases rest;exact .plain safe (Strings.Protocol.run_iff.mp hit)
      next => cases rest
    | regexp =>
      obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
      split at rest
      next f t =>
        split at rest
        next yes =>
          subst f
          cases rest
          exact .regexpCall safe rfl (get_iff.mpr hit) rfl
        next => cases rest
      next => cases rest

def apply (h : World) (r : Objects.Value) (sep : Separator) (d : Datum) :
    Option (List Text × World) := do
  let (.normal f,t) ← lookup h r splitKey | none
  if f = splitFn then
    let u ← gate t r sep d
    let (.normal s,w) ← Strings.toText StringCalls.ops u r | none
    return (← fields s sep d,w)
  else none

def Applied (h : World) (r : Objects.Value) (sep : Separator) (d : Datum)
    (result : List Text) (w : World) :=
  ∃ t u s, StringEdition.Listed .split ∧ Lookup h splitKey splitFn r t ∧
    Gate t r d sep u ∧
    Strings.Coerced StringCalls.ops u r .string StringScripts.codec.asText (.normal s,w) ∧
    Text.Representable s ∧ Fields s sep d result

theorem applied (ok : apply h r sep d = some (result,w)) : Applied h r sep d result w := by
  obtain ⟨method,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t =>
    split at rest
    next yes =>
      subst f
      obtain ⟨u,protocol,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨out,converted,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next s x =>
        obtain ⟨items,pieces,finish⟩ := Assign.bind_some_iff.mp rest
        cases finish
        exact ⟨t,u,s,StringEdition.listed _,looked read,gated protocol,
          Strings.coerce_iff.mp converted,Strings.representable converted,computed pieces⟩
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringSplit
