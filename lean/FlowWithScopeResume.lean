import FlowWithScopeEnumerate

/-!
Restore the lexical context saved by the actual continuation.
A throw skips the result store. A constructor returning a primitive
delivers the allocated receiver, while an explicit object wins.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

def closeCall (k : Stack) (dest : Option Reference) (created : Option ObjectId) : Exit → Task
  | .normal => store (callResult created .undef) (emit k .normal) dest
  | .returned v => store (callResult created v) (emit k .normal) dest
  | .raised v => emit k (.raised v)
  | .broken => .blocked "break crossed a function boundary"

theorem closeCall_eq (dest : Option Reference) (created : Option ObjectId) (e : Exit) :
    outcome (closeCall k dest created e) s = callExit s k dest created e := by
  cases e with
  | normal | returned =>
    rw [closeCall,store_eq,callExit,finish]; rfl
  | _ => rfl

def caught (k : Stack) (ctx : Context) (x : String) (b : Stmt) : Exit → Task
  | .raised v => .read fun s =>
    let (i,t) := s.fresh {role := .caught,cells := [⟨x,v,false⟩]}
    .write (t.event (.caught v)) (enterStmt k {ctx with scopes := i::ctx.scopes} b)
  | e => emit k e

theorem caught_eq (x : String) (b : Stmt) (e : Exit) :
    outcome (caught k ctx x b e) s = handle s k ctx x b e := by
  cases e <;> rfl

def resume (e : Exit) : Stack → Task
  | [] => .blocked "no enclosing continuation"
  | .next ctx b::k => match e with
    | .normal => enterStmt k ctx b
    | _ => emit k e
  | .handler ctx x b::k => caught k ctx x b e
  | .once::k => match e with
    | .broken => emit k .normal
    | _ => emit k e
  | .enumerating loop keys::k => continueFor k loop keys e
  | .call dest created::k => closeCall k dest created e

theorem resume_eq (e : Exit) : outcome (resume e k) s = WithScope.resume s e k := by
  cases k with
  | nil => rfl
  | cons head rest =>
    cases head with
    | next | once => cases e <;> rfl
    | handler => exact caught_eq _ _ _
    | enumerating => exact continueFor_eq _ _ _
    | call => exact closeCall_eq _ _ _

theorem resumed (dest : Option Reference) (created : Option ObjectId) :
    outcome (resume (.raised v) (.call dest created::k)) s = some ⟨s,k,.signal (.raised v)⟩ := rfl

theorem new_result (dest : Option Reference) (x : Values.Datum) :
    outcome (resume (.returned (.primitive x)) (.call dest (some i)::k)) s =
      (s.store (.object i) dest >>= fun u => deliver u k .normal) :=
  store_eq _ _ _

end JsProof.Test262.WithScopeComposition
