import Test262ErrorSequencePhases

/-!
Pre-reserved intrinsic and callback identities are referenced only by the fixed script forms. Has checks the actual proxy handler and target, and getters see their original receiver with no arguments. Coercion recognizes exactly the allowed method calls including the string hint. The event list records both user-visible pushes and first failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)

inductive Event where
  | has | read | symbol | exotic | showText | valueOf | skipped (method : Nat)
  | push (label : Text)
  deriving Repr, DecidableEq

abbrev Store := Heap (List Event)

def event (h : Store) (e : Event) : Store := {h with extra := h.extra ++ [e]}

def fail (h : Store) (e : Event) (m : Text) : Outcome (List Event) V :=
  let (i,u) := (event h e).allocate (ErrorAbrupt.testError m)
  (.throwValue (.object i),u)

theorem thrown (h : Store) (e : Event) (m : Text) :
    let t := (fail h e m).2
    h.node h.nodes.length = none ∧ t.node h.nodes.length = some (ErrorAbrupt.testError m) ∧
    t.extra = h.extra ++ [e] ∧ (fail h e m).1 = .throwValue (.object h.nodes.length) ∧
    ∀ j o, h.node j = some o → t.node j = some o :=
  ⟨h.allocate_fresh (ErrorAbrupt.testError m),(event h e).node_allocate _,rfl,rfl,
    fun j o old => Heap.allocate_preserves (h:=event h e) (i:=j) (o:=o) old _⟩

structure Labels where
  message : Text
  cause : Text
  first : Text
  second : Text
  deriving Lean.ToExpr

def ext : Key := .symbol 1
def fn (i : Nat) := Descriptor.fresh (.object i)
def plain : Object := {prototype := some 0}
def hooks (x y z : Descriptor) : Object :=
  { plain with properties := [(ext,x),(toStringKey,y),(valueOfKey,z)] }

def aggregate : Object :=
  { prototype := some 3, properties := [(varKey "prototype",.data (.object 20) false false false)] }

def realm (s : Labels) : Store :=
  ⟨ErrorAbrupt.initial.nodes ++ [
    aggregate,{prototype := some 4},
    plain,plain.put (varKey "has") (fn 23),plain,plain,
    plain.put causeKey (.accessor (some 26) none true true),plain,
    plain.put causeKey (.accessor (some 28) none true true),plain,
    plain.put messageKey (.fresh (text s.cause)),
    plain.put toStringKey (fn 31),plain,
    hooks (fn 33) (fn 34) (fn 35),plain,plain,plain,
    hooks (fn 33) (fn 34) (fn 35),
    hooks (.fresh .undef) (fn 34) (fn 35),
    hooks (.fresh .undef) (.fresh .undef) (fn 35)
  ], []⟩

def onRead (s : Labels) : Calls (List Event)
  | 26,.object 25,[],h => fail h .read s.second
  | 28,.object 27,[],h => (.normal (.object 29),event h (.push s.second))
  | _,_,_,h => (.typeError,h)

def trap (s : Labels) (h : Store) : ObjectId → V → List V → Option (Outcome (List Event) V)
  | 23,.object 22,[.object 24,key] =>
    if key = Proxies.Presence.keyValue causeKey then some (fail h .has s.first) else none
  | _,_,_ => none

def proxy (s : Labels) : Proxies.Presence.Hooks (List Event) where
  link _ i := if i = 21 then .live 24 22 else .ordinary
  method h i := do
    let (.normal (.object id),t) ← Objects.get (onRead s) h i (varKey "has") (.object i) 1 | none
    return (.normal (some id),t)
  call := trap s

def access (s : Labels) : ErrorCause.Access (List Event) :=
  {ErrorCause.ordinary (onRead s) with
    has := Proxies.Presence.run (proxy s)
    get h i k := if i = 21 then none else Objects.get (onRead s) h i k (.object i) h.nodes.length}

def exoticArg := Conversion.Exotic.argument (some .string)

def convert (s : Labels) (h : Store) : V → V → List V → Option (Outcome (List Event) V)
  | .object 31,.object 30,[] => some (.normal (text s.message),event h (.push s.first))
  | .object 33,.object 32,[hint] =>
    if hint = exoticArg then some (.normal (.symbol 2),event h .symbol) else none
  | .object 33,.object 36,[hint] =>
    if hint = exoticArg then some (fail h .exotic []) else none
  | .object 34,.object 37,[] => some (fail h .showText [])
  | .object 35,.object 38,[] => some (fail h .valueOf [])
  | .object f,.object 32,[] => some (fail h (.skipped f) [])
  | .object 34,.object 36,[] => some (.throwValue (text s.first),event h (.skipped 34))
  | .object 35,.object _,[] => some (.throwValue (text s.second),event h (.skipped 35))
  | _,_,_ => none

def ops (s : Labels) : Strings.Ops (List Event) :=
  {ErrorRender.ops (onRead s) with conversion := {
    get h i k := Objects.get (onRead s) h i k (.object i) h.nodes.length
    callable _ v := match v with
      | .object 31 | .object 33 | .object 34 | .object 35 => true
      | _ => false
    call := convert s } }

def finish : Finish (List Event) := fun i h => some (.normal (.object i),h)
def run (s : Labels) (h : Store) (arg opts : V) :=
  invoke (ops s) (access s) (onRead s) h 3 arg opts finish

def allocate (h : Store) (p : ObjectId) := (h.allocate (ErrorRender.make p none)).2
def array : Object := plain.put (varKey "length") (.data (.primitive (.number .posZero)) true false false)
def before (h : Store) := (h.allocate array).2
def agg (s : Labels) (h : Store) (arg : V) (iterator : Finish (List Event)) :=
  invoke (ops s) (access s) (onRead s) (before h) 19 arg .undef iterator

end JsProof.Test262.ErrorSequence
