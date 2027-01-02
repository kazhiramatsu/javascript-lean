import FlowTypedImmutableToken
import Test262TypedImmutableDefineMessage

/-! Read own descriptor fields in creation order, produce the JSON
text and perform the non-global replacement with its first capture. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
open TypedImmutableDefine (Emitted Members Safe Message)
open Values (Number Text)
open Objects (Descriptor Object Key)
open Assignments (ascii)
variable {v : Objects.Value} {xs : List Key} {o : Object} {u : Text}
open TypedImmutableDefine (code render join)
open Objects.Properties (Field)

def name : Key → Text
  | .string xs => xs
  | .symbol _ => []

theorem spelling (f : Field) : name f.key = ascii f.spelling := by
  cases f <;> rfl

def members (o : Object) : List Key → Code Unit Text
  | [] => .done []
  | key::ks =>
    fetch (o.own key) fun
      | .data v true true true =>
        (token v).bind fun units =>
          (members o ks).bind fun tail =>
            .done (join ([34] ++ name key ++ [34,58] ++ units) tail)
      | _ => .blocked "unexpected JSON descriptor"

theorem encoded (ok : Members o xs u) : eval (members o xs) = some u := by
  induction ok with
  | nil => rfl
  | @cons v tokenText ks tail f own value rest ih =>
    rw [members,Flow.Linear.Query.lookup,own]
    dsimp only [Option.bind_eq_bind,Option.bind,Descriptor.fresh]
    rw [Flow.Linear.Query.bind,token_eval value]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.Query.bind,ih]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [spelling]
    rfl

def message (o : Object) : Code Unit Text :=
  (members o o.creationOrder).bind fun xs =>
    let json := [123] ++ xs ++ [125]
    .read fun _ => .done (render json (code.seek json .posZero))

theorem described (ok : Message o u) : Trace (message o) () u () := by
  obtain ⟨_,_,_,_,t,hit,ordered,select,rfl⟩ := ok
  rw [Trace,Flow.Linear.Query.trace,message,Flow.Linear.Query.bind,encoded ordered]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Objects.RegExpCore.seek_iff.mpr select]
  rfl

end JsProof.Test262.ImmutableDefineFlow
