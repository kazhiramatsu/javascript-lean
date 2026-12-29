import Test262StackProxyCreate

/-!
Second log over an existing writable target, on the first post-heap. The handler assignment has the ordinary target as receiver. Both targets have their respective final values and the owner tags separate their logs.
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

def snapshot (v : Text) : World :=
  ⟨[{}, {prototype:=some 0}, {}, {}, {}, {}, {}, StackAccess.Realm.local_.prototype,
    old v,GeneratorMeta.fn 1 (label .own) 2,GeneratorMeta.fn 1 (label .write) 3,
    GeneratorMeta.fn 1 (label .define) 3,single.handlers,{},bag (text v) true true true], defineLog⟩

theorem compressed (v : Text) : snapshot v = updated v := rfl

def next (v s : Text) := setup (snapshot v) (old s) .logWrite .write
def second (v s : Text) := spawn (snapshot v) (old s) .logWrite .write
def inspectedOld (v s : Text) :=
  push (record (second v s) (.own (next v s).owner key))
    (IntrinsicOwn.materialize 0 (.fresh (text s)))
def logged (v s w : Text) := record (inspectedOld v s) (.write (next v s).owner key (text w))
def final (v s w : Text) := (logged v s w).setNode (next v s).target ((old s).put key (.fresh (text w)))
def secondLog (v s w : Text) :=
  let id := (next v s).owner
  [Event.own id key,.write id key (text w)]

theorem readOld (v s : Text) :
    own (ops (next v s)) 2 key (second v s) (next v s).proxy =
      some (.normal (some (.fresh (text s))),inspectedOld v s) := rfl

theorem writeYes (v s w : Text) :
    let p := next v s
    write (ops p) 2 2 p.proxy key (text w) (inspectedOld v s) p.proxy =
      some (.normal true,final v s w) := rfl

theorem updateInvoke (v s w : Text) :
    invoke (next v s) (second v s) w = some (.normal .undef,final v s w) :=
  throughSet (next v s) (by intro eq;cases eq) _ w (readOld v s) (writeYes v s w)

def onTarget (t : World) (i : ObjectId) (v : Text) :=
  Get inert t i key (.object i) 1 (.normal (text v),t)

structure Updated (v s w : Text) : Prop where
  first : Created v
  post : snapshot v = updated v
  distinct : single.owner ≠ (next v s).owner
  lookup : own (ops (next v s)) 2 key (second v s) (next v s).proxy =
      some (.normal (some (.fresh (text s))),inspectedOld v s)
  write : let p := next v s
          write (ops p) 2 2 p.proxy key (text w) (inspectedOld v s) p.proxy =
            some (.normal true,final v s w)
  inside : Set inert (logged v s w) (next v s).target key (text w) (.object (next v s).target) 1
    (.normal true,final v s w)
  returns : invoke (next v s) (second v s) w = some (.normal .undef,final v s w)
  trace : (final v s w).extra = defineLog ++ secondLog v s w
  before : onTarget (second v s) (next v s).target s
  after : onTarget (final v s w) (next v s).target w
  preserved : onTarget (final v s w) single.target v

theorem updatedBoth (v s w : Text) : Updated v s w :=
  ⟨createdData v,compressed v,(by intro eq;cases eq),readOld v s,writeYes v s w,set_iff.mpr rfl,
    updateInvoke v s w,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StackProxy
