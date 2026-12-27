import Test262ProxyCallReturn

/-!
Dispatch selects the proxy from the original receiver. Arguments, local
assertions, return effects and post-trap checks are sequenced explicitly.
Attaching a proxy as the receiver prototype performs no trap invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev ResultState := V × List Event × StoreState

def invoke (w : World) (op : Operation) : Option ResultState := do
  guard (supports w op)
  let f ← op.frame w
  let (es,g) ← perform f w.active.work
  let (reply,t) ← leave g w.active.exit
  let (v,r) ← finish t op reply
  return (v,op.called w.store :: es,r)

inductive Invoked (w : World) (op : Operation) : ResultState → Prop where
  | proxy : supports w op = true → op.frame w = some f →
    Performed f w.active.work (es,g) → leave g w.active.exit = some (reply,t) →
    finish t op reply = some (v,r) → Invoked w op (v,op.called w.store :: es,r)

theorem invoke_iff {w op out} : invoke w op = some out ↔ Invoked w op out := by
  constructor
  · intro ok
    rw [invoke] at ok
    obtain ⟨_,supported,ok⟩ := unpack ok
    obtain ⟨_,enter',ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,localRun,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,return',ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,done,ok⟩ := unpack ok
    cases ok
    exact .proxy (guarded supported) enter' (perform_iff.mp localRun) return' done
  · intro ok
    cases ok with
    | proxy supported enter' work returned done =>
      rw [invoke,supported]
      refine repack (show (guard true : Option Unit) = some () from rfl) ?_
      refine repack enter' ?_
      refine repack (perform_iff.mpr work) ?_
      refine repack returned ?_
      exact repack done rfl

def attachment (s : StoreState) : Request → Option (String × String)
  | .reparent x y => if s.idOf x == some s.proxy then none else some (x,y)
  | _ => none

def dispatch (w : World) (req : Request) : Option ResultState :=
  match attachment w.store req with
  | some (x,y) => do
    let i ← w.store.idOf x
    return (.object i,[],← attach w.store x y)
  | none => do invoke w (← route w.store req)

inductive Dispatched (w : World) (req : Request) : ResultState → Prop where
  | link : attachment w.store req = some (x,y) → w.store.idOf x = some i →
    attach w.store x y = some t → Dispatched w req (.object i,[],t)
  | trap : attachment w.store req = none → route w.store req = some op →
    Invoked w op out → Dispatched w req out

theorem dispatch_iff {w req out} : dispatch w req = some out ↔ Dispatched w req out := by
  constructor
  · intro ok
    cases path : attachment w.store req with
    | none =>
      rw [dispatch,path] at ok
      obtain ⟨_,picked,ok⟩ := unpack ok
      exact .trap path picked (invoke_iff.mp ok)
    | some pair =>
      obtain ⟨x,y⟩ := pair
      rw [dispatch,path] at ok
      obtain ⟨_,id',ok⟩ := unpack ok
      obtain ⟨_,linked,ok⟩ := unpack ok
      cases ok; exact .link path id' linked
  · intro ok
    cases ok with
    | link path id' hit =>
      rw [dispatch,path]; refine repack id' ?_; exact repack hit rfl
    | trap path hit called => rw [dispatch,path]; exact repack hit (invoke_iff.mpr called)

def receive (s : StoreState) (v : V) : Output → Option (List Event × StoreState)
  | .discard => some ([],s)
  | .save x => do return ([],← s.declare x v)
  | .check a => do
    let e ← observe (topLevel s) (.same (.value v) a)
    return ([e],s)

inductive Received (s : StoreState) (v : V) : Output → List Event × StoreState → Prop where
  | discard : Received s v .discard ([],s)
  | save : s.declare x v = some t → Received s v (.save x) ([],t)
  | check : Verified (topLevel s) (.same (.value v) a) e → Received s v (.check a) ([e],s)

theorem receive_iff {s v sink out} : receive s v sink = some out ↔ Received s v sink out := by
  constructor
  · intro ok
    cases sink with
    | discard => cases ok; exact .discard
    | save =>
      rw [receive] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .save hit
    | check =>
      rw [receive] at ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok; exact .check (observe_iff.mp hit)
  · intro ok
    cases ok with
    | discard => rfl
    | save hit => rw [receive]; exact repack hit rfl
    | check hit => rw [receive]; exact repack (observe_iff.mpr hit) rfl
end JsProof.Test262.ProxyCall
