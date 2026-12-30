import Test262PromiseDictionaryCheckRead
import ObjectKeys
import ObjectAccess

/-!
Evaluate each assertion using the returned object and its actual properties. String-key enumeration filters descriptors. Reflect.ownKeys keeps symbol identities. A missing property is accepted as undefined only on a proved null-prototype object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionary.Check
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Env := GeneratorMeta.Env

structure Context where
  heap : Store
  env : Env := []
  result : ObjectId
  compare : Bool := false

def Expected.get (ctx : Context) : Expected → Option V
  | .scalar d => some (.primitive d)
  | .prototype => some (.object GeneratorMeta.objectProto)
  | .localName x => GeneratorMeta.resolve x ctx.env

def allowed (ctx : Context) : Key → Bool
  | .string _ => true
  | .symbol n => decide (GeneratorMeta.resolve (if n = 0 then "sym" else "hiddenSym") ctx.env =
       some (.symbol n))

def keyValue : Key → V
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def item (h : Store) (id : ObjectId) (k : Key) : Option V := do
  let o ← h.node id
  match o.own k with
  | some (.data v ..) => return v
  | none => guard o.prototype.isNone; return .undef
  | _ => none

def select : List Key → Nat → Option Key
  | [],_ => none
  | k::_,0 => some k
  | _::xs,i+1 => select xs i

def observe (ctx : Context) (saved : Option (List Key)) (op : Access) : Option V := do
  let o ← ctx.heap.node ctx.result
  match op with
  | .parent none => return (o.prototype.map Objects.Value.object).getD (.primitive .null)
  | .parent (some k) =>
    guard (allowed ctx k)
    let .object id ← item ctx.heap ctx.result k | none
    return ((← ctx.heap.node id).prototype.map Objects.Value.object).getD (.primitive .null)
  | .property k rest =>
    guard (allowed ctx k)
    let v ← item ctx.heap ctx.result k
    match rest with
    | none => return v
    | some q =>
      let .object id := v | none
      item ctx.heap id q
  | .own k =>
    guard (allowed ctx k)
    return flag (o.own k).isSome
  | .keyAt i =>
    let ks ← saved
    return ((select ks i).map keyValue).getD .undef
  | .length true => return num (← saved).length
  | .length false => return num o.ownKeys.length

def visible (o : Object) : Key → Bool
  | .string t => (o.own (.string t)).any Descriptor.enumerable
  | .symbol _ => false

def order (o : Object) (strings : Bool) :=
  if strings then o.ownKeys.filter (visible o) else o.ownKeys

def passes (ctx : Context) (saved : Option (List Key)) : List Test → Bool
  | [] => true
  | .save::xs =>
    saved.isNone && (ctx.heap.node ctx.result).any (fun o => passes ctx (some o.ownKeys) xs)
  | .same q expected::xs =>
    (observe ctx saved q).any (fun actual =>
      (expected.get ctx).any (fun v => Properties.same actual v)) && passes ctx saved xs
  | .order strings names::xs =>
    ctx.compare && (ctx.heap.node ctx.result).any
      (fun o => decide (order o strings = names.map Key.string)) && passes ctx saved xs

inductive Checked (ctx : Context) : Option (List Key) → List Test → Prop where
  | done : Checked ctx saved []
  | save : ctx.heap.node ctx.result = some o →
    Checked ctx (some o.ownKeys) rest → Checked ctx none (.save::rest)
  | same : observe ctx saved q = some v → wanted.get ctx = some v →
    Checked ctx saved rest → Checked ctx saved (.same q wanted::rest)
  | order : ctx.compare = true → ctx.heap.node ctx.result = some o →
    Check.order o strings = names.map Key.string →
    Checked ctx saved rest → Checked ctx saved (.order strings names::rest)

theorem checked {ctx : Context} {saved xs} (ok : passes ctx saved xs = true) :
    Checked ctx saved xs := by
  induction xs generalizing saved with
  | nil => exact .done
  | cons x xs ih =>
    cases x with
    | save =>
      rw [passes,Bool.and_eq_true] at ok
      cases saved with
      | some _ => cases ok.1
      | none =>
        cases got : ctx.heap.node ctx.result with
        | none => rw [got] at ok; cases ok.2
        | some o => rw [got,Option.any_some] at ok; exact .save got (ih ok.2)
    | same q wanted =>
      rw [passes,Bool.and_eq_true] at ok
      cases got : observe ctx saved q with
      | none => rw [got] at ok; cases ok.1
      | some actual =>
        rw [got,Option.any_some] at ok
        cases expected : wanted.get ctx with
        | none => rw [expected] at ok; cases ok.1
        | some v =>
          rw [expected,Option.any_some] at ok
          have eq := (Properties.same_iff actual v).mp ok.1
          subst actual
          exact .same got expected (ih ok.2)
    | order strings names =>
      rw [passes,Bool.and_eq_true,Bool.and_eq_true] at ok
      cases got : ctx.heap.node ctx.result with
      | none => rw [got] at ok; cases ok.1.2
      | some o =>
        rw [got,Option.any_some] at ok
        exact .order ok.1.1 got (of_decide_eq_true ok.1.2) (ih ok.2)

end JsProof.Test262.PromiseDictionary.Check
