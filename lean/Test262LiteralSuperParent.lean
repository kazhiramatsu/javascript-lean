import Test262LiteralSuperRealm

/-!
Read and write the backing property through ordinary Get and Set. A failed callback makes the trace invalid. Only successful callback executions can enter a certified result, and no unsupported operation is interpreted as a JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSuper
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Kind Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)

def invalid (h : Store) : Objects.Outcome Memory V :=
  (.normal .undef,{h with extra := {h.extra with valid := false}})

def noCalls : Objects.Calls Memory := fun _ _ _ h => invalid h

def plain (h : Store) (id : ObjectId) (k : Key) : Option (V × Store) := do
  let (.normal v,t) ← Objects.get noCalls h id k (.object id) h.nodes.length | none
  guard t.extra.valid
  pure (v,t)

def assign (h : Store) (id : ObjectId) (k : Key) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set noCalls h id k v (.object id) h.nodes.length | none
  guard t.extra.valid
  pure t

theorem plain_read {h id k v t} (ok : plain h id k = some (v,t)) :
    Objects.Get noCalls h id k (.object id) h.nodes.length (.normal v,t) ∧ t.extra.valid = true := by
  obtain ⟨⟨ans,u⟩,seen,ok⟩ := unpack ok
  cases ans with
  | normal x =>
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    exact ⟨Objects.get_iff.mpr seen,GeneratorMeta.guarded yes⟩
  | _ => cases ok

theorem written {h id k v t} (ok : assign h id k v = some t) :
    Objects.Set noCalls h id k v (.object id) h.nodes.length (.normal true,t) ∧
      t.extra.valid = true := by
  obtain ⟨⟨ans,u⟩,seen,ok⟩ := unpack ok
  cases ans with
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      obtain ⟨_,yes,ok⟩ := unpack ok
      cases ok
      exact ⟨Objects.set_iff.mpr seen,GeneratorMeta.guarded yes⟩
  | _ => cases ok

def concat (s : Text) : V → Option V
  | .primitive (.number n) => do pure (.primitive (.text (s ++ (← NumberText.render n))))
  | _ => none

theorem numeric {s n v} (ok : concat s (.primitive (.number n)) = some v) :
    v = .primitive (.text (s ++ NumberText.spelling n)) ∧
      NumericText.toNumber (NumberText.spelling n) = some (NumberText.canonical n) := by
  obtain ⟨txt,printed,ok⟩ := unpack ok
  cases ok
  obtain ⟨text,back⟩ := NumberText.render_iff.mp printed
  subst txt
  exact ⟨rfl,back⟩

def base (h : Store) (self : ObjectId) : Base → List V → Option (V × Store)
  | .constant v,[] => some (v,h)
  | .prefix s,[v] => do pure (← concat s v,h)
  | .getter s,[] => do
    let (v,t) ← plain h self (key "_x")
    pure (← concat s v,t)
  | .setter,[v] => do pure (v,← assign h self (key "_x") v)
  | _,_ => none

def parent (h : Store) (methodId : ObjectId) (receiver : V) (args : List V) :
    Option (V × Store) := do
  let .object self := receiver | none
  let c ← retrieve methodId h.extra.methods
  let .base body := c.body | none
  let .object actual := AsyncActivation.bindThis LiteralMethod.globalId c.strict (.explicit self) | none
  base (log h (.called methodId receiver args)) actual body args

theorem original {h f recv xs v t} (ok : parent h f recv xs = some (v,t)) :
    ∃ c id b, retrieve f h.extra.methods = some c ∧ c.body = .base b ∧ recv = .object id ∧
      base (log h (.called f recv xs)) id b xs = some (v,t) := by
  cases recv with
  | object id =>
    obtain ⟨c,found,ok⟩ := unpack ok
    cases eq : c.body with
    | base b => exact ⟨c,id,b,found,eq,rfl,by rw [eq] at ok; exact ok⟩
    | inheritFrom => rw [eq] at ok; cases ok
  | _ => cases ok

def calls : Objects.Calls Memory := fun f self args h =>
  match parent h f self args with
  | some (v,t) => (.normal v,t)
  | none => invalid h

theorem actual {h f self args v t}
    (ok : calls f self args h = (.normal v,t)) (admit : t.extra.valid = true) :
    parent h f self args = some (v,t) := by
  rw [calls] at ok
  cases branch : parent h f self args with
  | none => rw [branch] at ok; cases ok; cases admit
  | some pair => obtain ⟨x,s⟩ := pair; rw [branch] at ok; cases ok; rfl

end JsProof.Test262.LiteralSuper
