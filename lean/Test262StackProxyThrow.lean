import Test262StackProxyFalse

/-!
Each user trap allocates a distinct Sentinel and unwinds through the pending method, preserving the exact object identity. The exception constructor is resolved through its prototype. Later attempts start from the post-catch heap.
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

def query₀ := setup withSentinel plain .sudden .own
def query := spawn withSentinel plain .sudden .own
def thrown (h : World) := push h instanceNode
def add₀ := setup (thrown query) plain .sudden .define
def addOne := spawn (thrown query) plain .sudden .define
def adding (v : Text) := claim addOne v
def put₀ (v s : Text) := setup (thrown (adding v)) (old s) .sudden .write
def putOne (v s : Text) := spawn (thrown (adding v)) (old s) .sudden .write

structure Abrupt (a v s w : Text) : Prop where
  constructor : Get inert withSentinel sentinel ErrorIdentity.prototypeKey (.object sentinel)
    1 (.normal (.object sentinelProto),withSentinel)
  query : own (ops query₀) 2 key StackProxy.query query₀.proxy = some (raise StackProxy.query)
  early : invoke query₀ StackProxy.query a = some (raise StackProxy.query)
  earlyCatch : Caught (thrown StackProxy.query) StackProxy.query.nodes.length
  missing : own (ops add₀) 2 key addOne add₀.proxy = some (.normal none,addOne)
  define : define (ops add₀) 2 key (P.desc (text v)) addOne add₀.proxy = some (raise (adding v))
  middle : invoke add₀ addOne v = some (raise (adding v))
  middleCatch : Caught (thrown (adding v)) (adding v).nodes.length
  present : let p := put₀ v s; let h := putOne v s
            own (ops p) 2 key h p.proxy = some (.normal (some (.fresh (text s))),h)
  write : let p := put₀ v s; let h := putOne v s
          write (ops p) 2 2 p.proxy key (text w) h p.proxy = some (raise h)
  last : invoke (put₀ v s) (putOne v s) w = some (raise (putOne v s))
  lastCatch : Caught (thrown (putOne v s)) (putOne v s).nodes.length
  fresh : StackProxy.query.nodes.length < (adding v).nodes.length ∧
    (adding v).nodes.length < (putOne v s).nodes.length

theorem earlyThrow : own (ops query₀) 2 key query query₀.proxy = some (raise query) := rfl

theorem midRead : own (ops add₀) 2 key addOne add₀.proxy = some (.normal none,addOne) := rfl

theorem midThrow (v : Text) : define (ops add₀) 2 key (P.desc (text v)) addOne add₀.proxy =
    some (raise (adding v)) := rfl

theorem endRead (v s : Text) :
    let p := put₀ v s; let t := putOne v s
    own (ops p) 2 key t p.proxy = some (.normal (some (.fresh (text s))),t) := rfl

theorem endThrow (v s w : Text) :
    let p := put₀ v s; let t := putOne v s
    write (ops p) 2 2 p.proxy key (text w) t p.proxy = some (raise t) := rfl

theorem earlyFailure (a : Text) : invoke query₀ query a = some (raise query) :=
  throughOwn _ (by decide) _ a earlyThrow

theorem defineFailure (v : Text) : invoke add₀ addOne v = some (raise (adding v)) :=
  throughDefine _ (by decide) _ v midRead (midThrow v)

theorem setFailure (v s w : Text) : invoke (put₀ v s) (putOne v s) w = some (raise (putOne v s)) :=
  throughSet (put₀ v s) (show (put₀ v s).proxy ≠ home by change 88 ≠ 7; decide)
    (putOne v s) w (endRead v s) (endThrow v s w)

theorem pushLength (h : World) (o : Object) :
    (push h o).nodes.length = h.nodes.length+1 := List.length_append

theorem spawnLength (h : World) (o : Object) (a : Action) (m : Method) :
    (spawn h o a m).nodes.length = h.nodes.length+6 := by
  unfold spawn enter
  rw [pushLength,pushLength,pushLength,pushLength,pushLength,pushLength]

theorem allocatedInOrder (v s : Text) :
    query.nodes.length < (adding v).nodes.length ∧
    (adding v).nodes.length < (putOne v s).nodes.length :=
  by
    unfold putOne
    rw [spawnLength]
    unfold thrown
    rw [pushLength]
    constructor
    · unfold adding claim addOne thrown
      rw [pushLength,spawnLength,pushLength]
      exact Nat.lt_add_of_pos_right (k:=8) (by decide)
    · exact Nat.lt_add_of_pos_right (k:=7) (by decide)

theorem abrupt (a v s w : Text) : Abrupt a v s w := by
  have first := earlyThrow
  have second := midRead
  have mid := midThrow v
  have third := endRead v s
  have last := endThrow v s w
  exact ⟨get_iff.mpr rfl,first,earlyFailure a,created rfl,
    second,mid,defineFailure v,created rfl,
    third,last,setFailure v s w,
    created rfl,allocatedInOrder v s⟩

end JsProof.Test262.StackProxy
