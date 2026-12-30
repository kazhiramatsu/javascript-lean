import Test262StackProxyTraps

/-!
Untrapped own lookup forwards to the target. Keep the distinction between a false internal trap result and the caller's TypeError. The failed define allocates the transient descriptor but leaves the target intact. Its post-state seeds the second attempt.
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

open JsProof.Objects.Proxies.Forward.Mutations (own define write)

def setup (h : World) (o : Object) (a : Action) (m : Method) :=
  begin (push h o) h.nodes.length a m
def spawn (h : World) (o : Object) (a : Action) (m : Method) :=
  enter (push h o) (setup h o a m)

def claim (h : World) (v : Text) := push h (bag (text v) true true true)

def a₀ := setup base plain .reject .define
def a := spawn base plain .reject .define
def left (v : Text) := claim a v

def b₀ (v s : Text) := setup (left v) (old s) .reject .write
def b (v s : Text) := spawn (left v) (old s) .reject .write

structure Refused (v s w : Text) : Prop where
  first : own (ops a₀) 2 key a a₀.proxy = some (.normal none,a)
  create : define (ops a₀) 2 key (P.desc (text v)) a a₀.proxy = some (.normal false,left v)
  leftThrows : invoke a₀ a v = some (.typeError,left v)
  leftIntact : (left v).node a₀.target = some plain
  second : let p := b₀ v s; let t := b v s
           own (ops p) 2 key t p.proxy = some (.normal (some (.fresh (text s))),t)
  set : let p := b₀ v s; let t := b v s
        write (ops p) 2 2 p.proxy key (text w) t p.proxy = some (.normal false,t)
  rightThrows : invoke (b₀ v s) (b v s) w = some (.typeError,b v s)
  rightIntact : (b v s).node (b₀ v s).target = some (old s)

theorem refused (v s w : Text) : Refused v s w := by
  have first : own (ops a₀) 2 key a a₀.proxy = some (.normal none,a) := rfl
  have create : define (ops a₀) 2 key (P.desc (text v)) a a₀.proxy = some (.normal false,left v) := rfl
  let p := b₀ v s
  let t := b v s
  have second : own (ops p) 2 key t p.proxy = some (.normal (some (.fresh (text s))),t) := rfl
  have refuse : write (ops p) 2 2 p.proxy key (text w) t p.proxy = some (.normal false,t) := rfl
  exact ⟨first,create,throughDefine _ (by decide) _ v first create,rfl,second,refuse,
    throughSet _ (show p.proxy ≠ home from by intro eq; cases eq) _ w second refuse,rfl⟩

end JsProof.Test262.StackProxy
