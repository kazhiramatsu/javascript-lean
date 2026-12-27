import Test262StringCallRealm
import ObjectArrayJoin

/-! Closed values in historical String method scripts. Array elements
are primitive. A pristine Array.prototype.toString delegates to join,
using ordinary ordered element reads. A direct length projection on a
string wrapper uses the immutable [[StringData]] length. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCalls
open Objects
open Values (Text Datum Number)
open StringScripts (World State Eval Argument getter codec)

def joinOps : ArrayJoin.Ops State where
  base := ArraySearch.ordinary getter (fun _ _ => none)
    (fun h v => match v with
      | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
      | _ => none)
  text h v := (codec.asText v).map (fun c => (c,h))

def join (h : World) (i : ObjectId) : Option (Outcome State Text) := do
  let o ← h.node i
  ArrayJoin.invoke joinOps h (.object i) .undef o.properties.length

theorem joined (ok : join h i = some out) :
    ∃ o cost, h.node i = some o ∧
      ArrayJoin.Executes joinOps h (.object i) .undef out cost ∧ cost ≤ o.properties.length := by
  obtain ⟨o,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨cost,ran,limit⟩ := ArrayJoin.invoke_iff.mp rest
  exact ⟨o,cost,hit,ran,limit⟩

def call (h : World) (fn r : Objects.Value) (xs : List Objects.Value) :=
  match fn,r with
  | .object 4,.object i =>
    (join h i).map (Outcome.map (fun s => Objects.Value.primitive (.text s)))
  | _,_ => StringScripts.call h fn r xs

def ops : Strings.Ops State :=
  {StringScripts.operations with conversion.call := call}

theorem array_call (ok : call h (.object 4) (.object i) [] = some out) :
    ∃ raw cost, ArrayJoin.Executes joinOps h (.object i) .undef raw cost ∧
      out = Outcome.map (fun s => Objects.Value.primitive (.text s)) raw := by
  obtain ⟨raw,ran,rfl⟩ := Assign.map_some ok
  obtain ⟨_,cost,_,executed,_⟩ := joined ran
  exact ⟨raw,cost,executed,rfl⟩

def array (xs : List Datum) : Eval Objects.Value := fun h => do
  let o ← Arrays.construct (some 1) (xs.map Objects.Value.primitive)
  return StringScripts.fresh h o

theorem constructed (ok : array xs h = some out) :
    ∃ o, Arrays.Constructs (some 1) (xs.map Objects.Value.primitive) (some o) ∧
      out = StringScripts.fresh h o := by
  obtain ⟨o,hit,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨o,Arrays.construct_iff.mp hit,(Option.some.inj done).symm⟩

inductive Input where
  | plain (x : Argument)
  | string (boxed : Bool) (x : Argument)
  | list (items : List Datum)
  | immediate (result : Option Datum)
  | discarded (x : Datum)
  | different (x y : Datum)
  | increment (b : Bool) (n : Nat)
  | length (name : String) (byCall : Bool) (shift : Int)
  deriving Repr, Lean.ToExpr

def converted (boxed : Bool) (x : Argument) : Eval Objects.Value := fun h => do
  let (v,t) ← StringScripts.evaluate x h
  if let .symbol _ := v then none
  let (.normal s,u) ← Strings.toText ops t v | none
  if boxed then StringScripts.simple (.boxed (.datum (.text s))) u
  else return (.primitive (.text s),u)

def contents (h : World) : Objects.Value → Option Text
  | .primitive (.text s) => some s
  | .object i => do
    let (_,.primitive (.text s)) ← h.extra.wrappers.find? (fun p => p.1 == i) | none
    return s
  | _ => none

def measure (h : World) (name : String) (byCall : Bool) : Option (Text × World) := do
  let v ← h.extra.read name
  if byCall then
    let .object i := v | none
    let (.normal f,t) ← StringScripts.lookup h i Conversion.toStringKey | none
    let (.normal (.primitive (.text s)),u) ← call t f v [] | none
    return (s,u)
  else return (← contents h v,h)

def Input.eval : Input → Eval Objects.Value
  | .plain x => StringScripts.evaluate x
  | .string boxed x => converted boxed x
  | .list items => array items
  | .immediate result => fun h => some (.primitive (result.getD .undef),h)
  | .discarded _ => fun h => some (.undef,h)
  | .different x y => fun h => some (.primitive (.flag (!Harness.strict x y)),h)
  | .increment b n => fun h => do
    guard (n ≤ 9007199254740991)
    return (.primitive (.number (.ofNat (if b then n+1 else n))),h)
  | .length name byCall shift => fun h => do
    let (s,t) ← measure h name byCall
    let z := StringSearch.amount s shift
    guard (s.length ≤ 9007199254740991 ∧ shift.natAbs ≤ 2^53 ∧ z.natAbs ≤ 2^53)
    return (.primitive (.number (.ofInt z)),t)

def args : List Input → Eval (List Objects.Value)
  | [] => fun h => some ([],h)
  | x :: xs => fun h => do
    let (v,t) ← x.eval h
    let (vs,u) ← args xs t
    return (v :: vs,u)

inductive Arguments : List Input → World → List Objects.Value → World → Prop where
  | nil : Arguments [] h [] h
  | cons : x.eval h = some (v,t) → Arguments xs t vs u → Arguments (x :: xs) h (v :: vs) u

theorem evaluated (hit : args xs h = some (vs,t)) : Arguments xs h vs t := by
  induction xs generalizing h vs with
  | nil => cases hit;exact .nil
  | cons x xs ih =>
    obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨more,r⟩,next,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .cons first (ih next)

end JsProof.Test262.StringCalls
