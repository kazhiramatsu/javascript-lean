import Test262StackProxyAround
import Test262StackProxyUpdate
import Test262StackProxyThrow

/-!
Project the chronological history into distinct trapLog arrays. The observed first method, key, most recent define row and every set row come from the operations themselves, including the descriptor identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

def Event.handler : Event → ObjectId
  | .own i _ | .define i .. | .write i .. => i

def Event.row : Event → List V
  | .own _ k => [text (ascii "gOPD"),Proxies.Presence.keyValue k]
  | .define _ k i => [text (ascii "define"),Proxies.Presence.keyValue k,.object i]
  | .write _ k v => [text (ascii "set"),Proxies.Presence.keyValue k,v]

def rows (id : ObjectId) (h : World) :=
  (h.extra.filter fun e => decide (e.handler = id)).map Event.row

def starts := [text (ascii "gOPD"),text (ascii "stack")]
def setterRow (s : Text) := [text (ascii "set"),text (ascii "stack"),text s]
def setterRows (s : Text) := [starts,setterRow s]
def defineRow (i : ObjectId) := [text (ascii "define"),text (ascii "stack"),Objects.Value.object i]

def sawSet : List (List V) → List (V × V)
  | [] => []
  | [tag,k,v]::more => if tag = text (ascii "set") then (k,v)::sawSet more else sawSet more
  | _::more => sawSet more

def lastDefine (prior : Option (List V)) : List (List V) → Option (List V)
  | [] => prior
  | (tag::r)::more =>
    lastDefine (if tag = text (ascii "define") then some (tag::r) else prior) more
  | []::more => lastDefine prior more

structure SetterLog (h : World) (id : ObjectId) (s : Text) : Prop where
  order : rows id h = setterRows s
  saw : sawSet (rows id h) = [(text (ascii "stack"),text s)]

theorem setterLog (eq : rows i h = setterRows s) : SetterLog h i s :=
  ⟨eq,by rw [eq];rfl⟩

theorem around (s : Text) : Wrapped s ∧ SetterLog (done s) outer.owner s :=
  ⟨wrapped s,setterLog rfl⟩

structure Logs (v s w : Text) : Prop where
  ran : Updated v s w
  first : rows single.owner (updated v) = [starts,defineRow consulted.nodes.length]
  last : lastDefine none (rows single.owner (updated v)) = some (defineRow consulted.nodes.length)
  second : SetterLog (final v s w) (next v s).owner w
  retained : rows single.owner (final v s w) = rows single.owner (updated v)

theorem logs (v s w : Text) : Logs v s w :=
  ⟨updatedBoth v s w,rfl,rfl,setterLog rfl,rfl⟩

end JsProof.Test262.StackProxy
