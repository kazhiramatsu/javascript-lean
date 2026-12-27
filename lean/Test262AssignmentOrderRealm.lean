import Test262AssignmentOrderLog

/-!
Create ordinary objects and give each observable method a stable
identity. Key coercion uses the shared exotic lookup and ordinary
string-hint path. Entries in the private store model closed bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

def allocate (h : World) (name : String) (o : Object) : V × World :=
  let (id,t) := h.allocate o
  let value := Value.object id
  (value,put t name value)

def function (h : World) (name : String) (result : V) : V × World :=
  let (fn,t) := ObjectBox.generated h result
  (fn,put t name fn)

def propKey (h : World) (name result : String) : V × World :=
  let (fn,h) := function h (name ++ ".toString") (str result)
  let (obj,t) := ObjectBox.literalObject h [(key "toString",fn)]
  (obj,put t name obj)

def source (h : World) : Option (V × World) := do
  let (.object getter,h) := function h "source.get" .undef | none
  return allocate h "source" {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "p",.accessor (some getter) none true true)]}

def target (h : World) : Option (V × World) := do
  let (.object setter,h) := function h "target.set" .undef | none
  return allocate h "target" {
    prototype := some ObjectBox.Brand.ordinary.prototype
    properties := [(key "q",.accessor none (some setter) true true)]}

def dispatch (name member : String) (label : Text) (arity : Nat)
    (h : World) (fn self : V) (args : List V) : Option (Outcome State V) := do
  guard (decide (ObjectBox.lookup h name = some self))
  guard (decide (ObjectBox.lookup h (name ++ member) = some fn))
  guard (decide (args.length = arity))
  let .object id := fn | none
  let result ← ObjectBox.functionResult h id
  return (.normal result,← push h label)

def calls (name member : String) (label : Text) (arity : Nat) : Objects.Calls State :=
  fun fn self args h =>
    (dispatch name member label arity h (.object fn) self args).getD (.typeError,h)

def converter (name : String) (label : Text) : Conversion.Operations State :=
  {Compound.conversion with call := dispatch name ".toString" label 0}

def convert (name : String) (label : Text) :=
  CompoundAccess.toKey (converter name label)

def hooks (p : Program) : Hooks State where
  realm := ObjectBox.realm
  calls := calls "target" ".set" p.setter 1
  toKey := convert "targetKey" p.convert

variable {name member : String} {label : Text} {arity : Nat} {h t : World}
  {fn : ObjectId} {self result : V} {args : List V}

theorem dispatch_iff :
    dispatch name member label arity h (.object fn) self args = some (.normal result,t) ↔
      ObjectBox.lookup h name = some self ∧
      ObjectBox.lookup h (name ++ member) = some (.object fn) ∧ args.length = arity ∧
      ObjectBox.functionResult h fn = some result ∧ Pushed h label t := by
  unfold dispatch
  constructor
  · intro ok
    obtain ⟨_,receiver,ok⟩ := unpack ok
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨_,count,ok⟩ := unpack ok
    obtain ⟨_,ret,ok⟩ := unpack ok
    obtain ⟨_,saved,done⟩ := unpack ok
    cases done
    exact ⟨of_decide_eq_true (guarded receiver),of_decide_eq_true (guarded method),
      of_decide_eq_true (guarded count),ret,push_iff.mp saved⟩
  · rintro ⟨receiver,method,count,ret,saved⟩
    exact repack (require_eq receiver) (repack (require_eq method) (repack (require_eq count)
      (repack ret (repack (push_iff.mpr saved) rfl))))

theorem call_logged (ran : calls name member label arity fn self args h = (.normal result,t)) :
    ObjectBox.lookup h name = some self ∧
      ObjectBox.lookup h (name ++ member) = some (.object fn) ∧ args.length = arity ∧
      ObjectBox.functionResult h fn = some result ∧ Pushed h label t := by
  apply dispatch_iff.mp
  rw [calls] at ran
  cases seen : dispatch name member label arity h (.object fn) self args with
  | none => rw [seen] at ran; cases ran
  | some out => rw [seen] at ran; exact congrArg some ran
end JsProof.Test262.AssignmentOrder
